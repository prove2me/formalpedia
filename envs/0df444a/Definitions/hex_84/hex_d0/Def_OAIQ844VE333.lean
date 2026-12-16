-- Prove2me | Definitions.hex_84.hex_d0.Def_OAIQ844VE333
-- name    : OAIQ844VE333
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:36:19.588652+00:00
-- url     : https://prove2.me/theorems/84d0660f-051b-5cf9-aa92-db0a3cd221b0
-- title:
--   Definitions bundle OAIQ844VE333 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 276 declarations of OpenAI's Lean: 11 definitions and 265 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2539`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2556`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2579`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2585`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2594`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2605`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2617`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2619`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2626`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2660`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_2673`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE314` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE346` and `OAIQ844VE347`.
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_dd.hex_f5.Def_OAIQ844VE314

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec97860_2686_1_1953 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C) ec97860_2686_1_54 ec97860_2686_1_489 :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1509 n I A C ec97860_2686_1_54 (ec97860_2686_1_766 n) ec97860_2686_1_489 (ec97860_2686_1_1877 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1960 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_836 d) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_881 (ec97860_2686_1_1947 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1965 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1963 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1966 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_2686_1_1963 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1967 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1963 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1969 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1963 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1973 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_2686_1_1963 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1974 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1963 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1979 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_884 (ec97860_2686_1_1957 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1980 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_836 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_881 (ec97860_2686_1_1957 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1981 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_856 (ec97860_2686_1_1957 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1983 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) d t :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_889 (ec97860_2686_1_1957 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1985 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1977 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1986 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C) ec97860_2686_1_32 ec97860_2686_1_444 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1553 I A C ec97860_2686_1_32 (ec97860_2686_1_897 I A C) ec97860_2686_1_444 (ec97860_2686_1_1892 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1987 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1977 n I A ec_h0 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1977 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1977 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1992 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1977 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1977 n I A ec_h0 C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_2686_1_1977 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1993 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1977 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1977 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1977 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1994 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1977 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1977 n I A ec_h0 C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1977 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1997 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1977 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2020 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C) ec97860_2686_1_121 (ec97860_2686_1_1542 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1754 I A ec_h0 ec_h2 C ec97860_2686_1_121 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1542 I A ec_h0 ec_h2) (ec97860_2686_1_1757 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2052 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2053 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2058 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2061 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1236) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364 (nat_lit 1)) :=
  ec97860_2686_1_1330 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec97860_2686_1_2012

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2066 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_932 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2067 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) d t :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2068 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_932 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2069 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2071 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2072 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2073 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2074 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2075 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2076 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2077 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2095 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42628) ec97860_2686_1_220 (ec97860_2686_1_1736 I A ec_h0 ec_h2 C) ec97860_2686_1_55 ec97860_2686_1_530 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1754 I A ec_h0 ec_h2 C ec97860_2686_1_55 (ec97860_2686_1_1299 I A ec_h0 ec_h2) ec97860_2686_1_530 (ec97860_2686_1_2020 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2111 :
    @LE.le.{0} Real Real.instLE ec97860_2686_1_259 ec97860_2686_1_168 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1422 (Nat.add ec97860_2686_1_471 ec97860_2686_1_694) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1422 ec97860_2686_1_259 ec97860_2686_1_168 ec97860_2686_1_471 ec97860_2686_1_694 (ec97860_2686_1_1471 ec97860_2686_1_160 ec97860_2686_1_323 (nat_lit 425) (ec97860_2686_1_1440 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec97860_2686_1_1944)) (ec97860_2686_1_1474 ec97860_2686_1_94 ec97860_2686_1_625 (nat_lit 128) (ec97860_2686_1_1435 ec97860_2686_1_136 ec97860_2686_1_94 ec97860_2686_1_1145 ec97860_2686_1_1432))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2120 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.mul (Nat.succ (nat_lit 63)) ec97860_2686_1_928) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1559 I A C ec97860_2686_1_928 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_2686_1_1552 I A C) (ec97860_2686_1_454 I A C) (ec97860_2686_1_897 I A C) ec97860_2686_1_668 ec97860_2686_1_538 (ec97860_2686_1_1560 I A C (ec97860_2686_1_396 I A C) ec97860_2686_1_565 (nat_lit 20) (ec97860_2686_1_1545 I A C ec97860_2686_1_129 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1214 I A C) (ec97860_2686_1_1548 I A C))) (ec97860_2686_1_1557 I A C ec97860_2686_1_32 (ec97860_2686_1_897 I A C) ec97860_2686_1_444 (ec97860_2686_1_1892 I A C)) (ec97860_2686_1_746 I A C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2121 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C)) (Nat.add ec97860_2686_1_854 ec97860_2686_1_951) Bool.false → @LE.le.{0} Real Real.instLE ec97860_2686_1_244 (ec97860_2686_1_490 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec97860_2686_1_186 (ec97860_2686_1_1317 n I A C) (Nat.add ec97860_2686_1_854 ec97860_2686_1_951) ec97860_2686_1_244 (ec97860_2686_1_490 I A C) (Nat.mul (nat_lit 2125) ec97860_2686_1_339) (Nat.mul (nat_lit 64) ec97860_2686_1_605) (ec97860_2686_1_1522 n I A C ec97860_2686_1_160 ec97860_2686_1_339 (nat_lit 2125) (ec97860_2686_1_1514 n I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec97860_2686_1_1953 n I A C))) (ec97860_2686_1_1519 n I A C (ec97860_2686_1_396 I A C) ec97860_2686_1_605 (nat_lit 64) (ec97860_2686_1_1511 n I A C ec97860_2686_1_115 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1116 n) (ec97860_2686_1_1506 n I A C))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2122 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec97860_2686_1_244 (ec97860_2686_1_490 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.add ec97860_2686_1_517 ec97860_2686_1_678) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1552 I A C) ec97860_2686_1_244 (ec97860_2686_1_490 I A C) ec97860_2686_1_517 ec97860_2686_1_678 (ec97860_2686_1_1560 I A C ec97860_2686_1_160 ec97860_2686_1_379 (nat_lit 2125) (ec97860_2686_1_1545 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 175376)) (ec97860_2686_1_1986 I A C))) (ec97860_2686_1_1565 I A C (ec97860_2686_1_396 I A C) ec97860_2686_1_588 (nat_lit 64) (ec97860_2686_1_1557 I A C ec97860_2686_1_129 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1214 I A C) (ec97860_2686_1_1548 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2123 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_797 (ec97860_2686_1_1927 n I A ec_h0 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_797 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1927 n I A ec_h0 C) (ec97860_2686_1_1979 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2127 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec97860_2686_1_244 (ec97860_2686_1_802 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.add ec97860_2686_1_426 ec97860_2686_1_623) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1521 n I A C ec97860_2686_1_244 (ec97860_2686_1_802 n) ec97860_2686_1_426 ec97860_2686_1_623 (ec97860_2686_1_1519 n I A C ec97860_2686_1_160 ec97860_2686_1_322 (nat_lit 2125) (ec97860_2686_1_1511 n I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec97860_2686_1_1953 n I A C))) (ec97860_2686_1_1522 n I A C (ec97860_2686_1_766 n) ec97860_2686_1_456 (nat_lit 64) (ec97860_2686_1_1514 n I A C ec97860_2686_1_54 (ec97860_2686_1_766 n) ec97860_2686_1_489 (ec97860_2686_1_1877 n I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1279) ec97860_2686_1_1410 Bool.false → @LE.le.{0} Real Real.instLE ec97860_2686_1_259 ec97860_2686_1_829 :=
  ec97860_2686_1_381 ec97860_2686_1_1279 ec97860_2686_1_1410 ec97860_2686_1_259 ec97860_2686_1_829 ec97860_2686_1_548 ec97860_2686_1_589 (ec97860_2686_1_1474 ec97860_2686_1_160 ec97860_2686_1_316 (nat_lit 425) (ec97860_2686_1_1435 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec97860_2686_1_1944)) (ec97860_2686_1_1471 ec97860_2686_1_790 ec97860_2686_1_466 (nat_lit 128) (ec97860_2686_1_1440 ec97860_2686_1_18 ec97860_2686_1_790 ec97860_2686_1_448 ec97860_2686_1_1860)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2132 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C)) (Nat.add ec97860_2686_1_989 ec97860_2686_1_987) Bool.false → @LE.le.{0} Real Real.instLE ec97860_2686_1_239 (ec97860_2686_1_939 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 175376) ec97860_2686_1_198 (ec97860_2686_1_1460 I A C) (Nat.add ec97860_2686_1_989 ec97860_2686_1_987) ec97860_2686_1_239 (ec97860_2686_1_939 I A C) (Nat.mul (nat_lit 10625) ec97860_2686_1_342) (Nat.mul (nat_lit 16) ec97860_2686_1_435) (ec97860_2686_1_1565 I A C ec97860_2686_1_160 ec97860_2686_1_342 (nat_lit 10625) (ec97860_2686_1_1557 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 175376)) (ec97860_2686_1_1986 I A C))) (ec97860_2686_1_1560 I A C (ec97860_2686_1_897 I A C) ec97860_2686_1_435 (nat_lit 16) (ec97860_2686_1_1545 I A C ec97860_2686_1_32 (ec97860_2686_1_897 I A C) ec97860_2686_1_444 (ec97860_2686_1_1892 I A C))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2134 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_869 (ec97860_2686_1_2023 n I A ec_h0 ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_869 ec97860_2686_1_94 (ec97860_2686_1_2023 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2069 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2141 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_749 (ec97860_2686_1_1893 n I ec_h0) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_749 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1893 n I ec_h0) (ec97860_2686_1_2123 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2146 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)) (ec97860_2686_1_842 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_784 ec97860_2686_1_718) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2029 I A ec_h0 ec_h2 C ec97860_2686_1_718 (ec97860_2686_1_842 I A C) (ec97860_2686_1_1901 I A ec_h0 ec_h2) (ec97860_2686_1_2130 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2150 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_826 (ec97860_2686_1_1959 n I A ec_h0 ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_826 ec97860_2686_1_790 (ec97860_2686_1_1959 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2134 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2151 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_737 (ec97860_2686_1_1869 n I ec_h0) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_737 ec97860_2686_1_94 (ec97860_2686_1_1869 n I ec_h0) (ec97860_2686_1_2141 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2153 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.mul (Nat.succ (nat_lit 63)) ec97860_2686_1_868) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1512 n I A C) ec97860_2686_1_868 Bool.false (nat_lit 63) (ec97860_2686_1_1521 n I A C (ec97860_2686_1_766 n) (ec97860_2686_1_396 I A C) ec97860_2686_1_429 ec97860_2686_1_575 (ec97860_2686_1_1511 n I A C ec97860_2686_1_54 (ec97860_2686_1_766 n) ec97860_2686_1_489 (ec97860_2686_1_1877 n I A C)) (ec97860_2686_1_1514 n I A C ec97860_2686_1_115 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1116 n) (ec97860_2686_1_1506 n I A C)) (ec97860_2686_1_2138 n c H I A ec_h0 ec_h2 C h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2159 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C)) (ec97860_2686_1_37 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836 ec97860_2686_1_696) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_696 (ec97860_2686_1_37 n) (ec97860_2686_1_1827 n I ec_h0) (ec97860_2686_1_2151 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2160 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_696 (ec97860_2686_1_1827 n I ec_h0) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_696 (ec97860_2686_1_37 n) (ec97860_2686_1_1827 n I ec_h0) (ec97860_2686_1_2151 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2162 :
    @LE.le.{0} Real Real.instLE ec97860_2686_1_280 ec97860_2686_1_177 :=
  ec97860_2686_1_375 ec97860_2686_1_1288 (Nat.add ec97860_2686_1_890 ec97860_2686_1_973) ec97860_2686_1_280 ec97860_2686_1_177 ec97860_2686_1_475 (Nat.mul (nat_lit 128) ec97860_2686_1_460) (ec97860_2686_1_1466 ec97860_2686_1_160 ec97860_2686_1_406 (nat_lit 297) (ec97860_2686_1_1451 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec97860_2686_1_1917)) (ec97860_2686_1_1473 ec97860_2686_1_83 ec97860_2686_1_460 (nat_lit 128) (ec97860_2686_1_1438 ec97860_2686_1_56 ec97860_2686_1_83 ec97860_2686_1_459 ec97860_2686_1_1858)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1454 ec97860_2686_1_890 ec97860_2686_1_973 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1454 ec97860_2686_1_818 Bool.false (nat_lit 593) (ec97860_2686_1_1464 ec97860_2686_1_160 ec97860_2686_1_783 ec97860_2686_1_386 ec97860_2686_1_640 (ec97860_2686_1_1438 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec97860_2686_1_1917) (ec97860_2686_1_1451 ec97860_2686_1_105 ec97860_2686_1_783 ec97860_2686_1_776 ec97860_2686_1_1450) ec97860_2686_1_1494)) (ec97860_2686_1_1464 ec97860_2686_1_816 ec97860_2686_1_169 ec97860_2686_1_669 ec97860_2686_1_636 (ec97860_2686_1_1473 ec97860_2686_1_783 ec97860_2686_1_594 (nat_lit 594) (ec97860_2686_1_1438 ec97860_2686_1_105 ec97860_2686_1_783 ec97860_2686_1_776 ec97860_2686_1_1450)) (ec97860_2686_1_1466 ec97860_2686_1_83 ec97860_2686_1_519 (nat_lit 256) (ec97860_2686_1_1451 ec97860_2686_1_56 ec97860_2686_1_83 ec97860_2686_1_459 ec97860_2686_1_1858)) ec97860_2686_1_563))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2164 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_785 (ec97860_2686_1_1935 n I A ec_h0 ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_785 (ec97860_2686_1_263 I ec_h0) (ec97860_2686_1_1935 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2150 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2169 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_609 (ec97860_2686_1_1783 I ec_h0) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_609 (ec97860_2686_1_766 n) (ec97860_2686_1_1783 I ec_h0) (ec97860_2686_1_2160 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2173 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_755 (ec97860_2686_1_1904 n I A ec_h0 ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_755 (ec97860_2686_1_287 A ec_h2) (ec97860_2686_1_1904 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2164 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2176 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_431 (ec97860_2686_1_1652 I ec_h0) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_431 ec97860_2686_1_790 (ec97860_2686_1_1652 I ec_h0) (ec97860_2686_1_2169 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2178 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_783) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_836 ec97860_2686_1_370) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1960 n I A ec_h2 C ec97860_2686_1_370 ec97860_2686_1_783 ec97860_2686_1_1284 (ec97860_2686_1_2172 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2182 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_833 ec97860_2686_1_595) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2046 n I A ec_h0 ec_h2 C ec97860_2686_1_595 n (ec97860_2686_1_1861 I A ec_h0 ec_h2) (ec97860_2686_1_2170 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2185 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_370 ec97860_2686_1_1517 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_370 (ec97860_2686_1_263 I ec_h0) ec97860_2686_1_1517 (ec97860_2686_1_2176 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2187 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_722 (ec97860_2686_1_1880 n I A C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_722 (ec97860_2686_1_801 I A ec_h0 ec_h2) (ec97860_2686_1_1880 n I A C) (ec97860_2686_1_2173 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2191 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_207 ec97860_2686_1_1013 :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_207 ec97860_2686_1_305 ec97860_2686_1_1013 (ec97860_2686_1_2179 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2193 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_207 ec97860_2686_1_1013 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_207 ec97860_2686_1_783 ec97860_2686_1_1013 (ec97860_2686_1_2185 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2194 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C)) ec97860_2686_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836 ec97860_2686_1_207) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_207 ec97860_2686_1_783 ec97860_2686_1_1013 (ec97860_2686_1_2185 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2195 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_783) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_836 ec97860_2686_1_207) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_207 ec97860_2686_1_783 ec97860_2686_1_1013 (ec97860_2686_1_2185 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2197 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_108 ec97860_2686_1_767 :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_108 ec97860_2686_1_83 ec97860_2686_1_767 (ec97860_2686_1_2191 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2201 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_660 (ec97860_2686_1_1826 n I A C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_660 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1826 n I A C) (ec97860_2686_1_2187 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2202 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_108 ec97860_2686_1_767 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_108 ec97860_2686_1_83 ec97860_2686_1_767 (ec97860_2686_1_2193 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2203 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_38 ec97860_2686_1_388 :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_38 ec97860_2686_1_160 ec97860_2686_1_388 (ec97860_2686_1_2197 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2205 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_2686_1_37 n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_2686_1_37 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_790 (ec97860_2686_1_37 n) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_94 ec97860_2686_1_790 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec97860_2686_1_228 ec97860_2686_1_981 (Nat.add ec97860_2686_1_470 ec97860_2686_1_1303) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_94 (nat_lit 0) (ec97860_2686_1_292 ec97860_2686_1_151) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec97860_2686_1_1154) (ec97860_2686_1_1151 ec97860_2686_1_151 ec97860_2686_1_94 ec97860_2686_1_742 ec97860_2686_1_1148) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec97860_2686_1_1168 ec97860_2686_1_470 ec97860_2686_1_1303 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec97860_2686_1_1154 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_85 (nat_lit 0) ec97860_2686_1_341 ec97860_2686_1_1167 (ec97860_2686_1_1153 (nat_lit 1) ec97860_2686_1_85 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec97860_2686_1_1852) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_783 ec97860_2686_1_85 ec97860_2686_1_1713 ec97860_2686_1_946)) (ec97860_2686_1_1168 ec97860_2686_1_644 ec97860_2686_1_1126 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1154 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_83 (nat_lit 0) ec97860_2686_1_528 ec97860_2686_1_1167 (ec97860_2686_1_1153 ec97860_2686_1_33 ec97860_2686_1_83 ec97860_2686_1_350 ec97860_2686_1_1748) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3400) ec97860_2686_1_146 ec97860_2686_1_1105 (Nat.add ec97860_2686_1_654 ec97860_2686_1_796) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_83 (nat_lit 0) (ec97860_2686_1_176 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec97860_2686_1_1221) (ec97860_2686_1_1213 (nat_lit 1) ec97860_2686_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec97860_2686_1_1788) (nat_lit 255) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1221 ec97860_2686_1_654 ec97860_2686_1_796 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1221 ec97860_2686_1_464 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec97860_2686_1_1221 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_783 (nat_lit 0) ec97860_2686_1_312 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec97860_2686_1_1221) (ec97860_2686_1_1220 ec97860_2686_1_11 ec97860_2686_1_783 ec97860_2686_1_378 ec97860_2686_1_1212) ec97860_2686_1_1713)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1221 ec97860_2686_1_816 ec97860_2686_1_169 ec97860_2686_1_531 ec97860_2686_1_317 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1221 ec97860_2686_1_783 ec97860_2686_1_367 (nat_lit 594) (ec97860_2686_1_1213 ec97860_2686_1_11 ec97860_2686_1_783 ec97860_2686_1_378 ec97860_2686_1_1212)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec97860_2686_1_1221 ec97860_2686_1_83 ec97860_2686_1_215 (nat_lit 256) (ec97860_2686_1_1220 (nat_lit 1) ec97860_2686_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec97860_2686_1_1788)) ec97860_2686_1_563))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec97860_2686_1_1154 ec97860_2686_1_511 ec97860_2686_1_94 ec97860_2686_1_834 ec97860_2686_1_600 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec97860_2686_1_1154 ec97860_2686_1_178 ec97860_2686_1_83 ec97860_2686_1_455 ec97860_2686_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1154 ec97860_2686_1_85 ec97860_2686_1_366 (nat_lit 1) (ec97860_2686_1_1151 (nat_lit 1) ec97860_2686_1_85 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec97860_2686_1_1852)) (ec97860_2686_1_1151 ec97860_2686_1_33 ec97860_2686_1_83 ec97860_2686_1_350 ec97860_2686_1_1748)) (ec97860_2686_1_1153 ec97860_2686_1_151 ec97860_2686_1_94 ec97860_2686_1_742 ec97860_2686_1_1148) ec97860_2686_1_559)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec97860_2686_1_790 ec97860_2686_1_94 ec97860_2686_1_896)) (ec97860_2686_1_2136 n c H I A ec_h0 ec_h2 C h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2208 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_165 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec97860_2686_1_165 I ec_h0) n (ec97860_2686_1_1089 n c H I A ec_h0 ec_h2 C h) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec97860_2686_1_31 I ec_h0)).1 (ec97860_2686_1_2205 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2209 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_157 A ec_h2)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec97860_2686_1_157 A ec_h2) n (ec97860_2686_1_1094 n c H I A ec_h0 ec_h2 C h) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec97860_2686_1_78 A ec_h2)).1 (ec97860_2686_1_2205 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2211 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) ec97860_2686_1_38 ec97860_2686_1_388 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1983 n I A ec_h0 C ec97860_2686_1_38 ec97860_2686_1_160 ec97860_2686_1_388 (ec97860_2686_1_2202 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2212 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_567 (ec97860_2686_1_1753 n) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_567 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1753 n) (ec97860_2686_1_2201 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2218 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_37 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_932 ec97860_2686_1_478) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_478 (ec97860_2686_1_37 n) (ec97860_2686_1_1719 n) (ec97860_2686_1_2212 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2219 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_478 (ec97860_2686_1_1719 n) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_478 (ec97860_2686_1_37 n) (ec97860_2686_1_1719 n) (ec97860_2686_1_2212 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2221 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_376 ec97860_2686_1_1507 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_376 (ec97860_2686_1_766 n) ec97860_2686_1_1507 (ec97860_2686_1_2219 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2225 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)) ec97860_2686_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_932 ec97860_2686_1_183) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_183 ec97860_2686_1_783 ec97860_2686_1_1021 (ec97860_2686_1_2221 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2226 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_783) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_932 ec97860_2686_1_183) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_183 ec97860_2686_1_783 ec97860_2686_1_1021 (ec97860_2686_1_2221 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2227 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_183 ec97860_2686_1_1021 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_183 ec97860_2686_1_783 ec97860_2686_1_1021 (ec97860_2686_1_2221 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2228 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_143 ec97860_2686_1_780 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_143 ec97860_2686_1_83 ec97860_2686_1_780 (ec97860_2686_1_2227 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2229 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) ec97860_2686_1_76 ec97860_2686_1_479 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2067 n I A ec_h0 ec_h2 C ec97860_2686_1_76 ec97860_2686_1_85 ec97860_2686_1_479 (ec97860_2686_1_2228 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2231 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec97860_2686_1_283 ec97860_2686_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_934 ec97860_2686_1_930) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2037 I A ec_h0 ec_h2 C ec97860_2686_1_283 ec97860_2686_1_235 ec97860_2686_1_934 ec97860_2686_1_930 (ec97860_2686_1_2031 I A ec_h0 ec_h2 C ec97860_2686_1_148 ec97860_2686_1_283 (ec97860_2686_1_1321 I A ec_h0 ec_h2) (ec97860_2686_1_2198 I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) ec97860_2686_1_160 ec97860_2686_1_882 (nat_lit 4) (ec97860_2686_1_2215 I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2232 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1112 ec97860_2686_1_1159) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1967 n I A ec_h2 C (ec97860_2686_1_287 A ec_h2) (ec97860_2686_1_37 n) ec97860_2686_1_1112 ec97860_2686_1_1159 (ec97860_2686_1_1960 n I A ec_h2 C ec97860_2686_1_431 (ec97860_2686_1_287 A ec_h2) ec97860_2686_1_1650 (ec97860_2686_1_2165 n I A ec_h2 C)) (ec97860_2686_1_2156 n I A ec_h2 C) (ec97860_2686_1_2209 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2233 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_934 ec97860_2686_1_930) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2231 I A ec_h0 ec_h2 C ec97860_2686_1_841

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2234 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_1123 I A ec_h0 ec_h2) ec97860_2686_1_283) (Nat.add ec97860_2686_1_830 ec97860_2686_1_912) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2034 I A ec_h0 ec_h2 C (ec97860_2686_1_1123 I A ec_h0 ec_h2) ec97860_2686_1_283 ec97860_2686_1_830 ec97860_2686_1_912 (ec97860_2686_1_2217 I A ec_h0 ec_h2 C) (ec97860_2686_1_2029 I A ec_h0 ec_h2 C ec97860_2686_1_148 ec97860_2686_1_283 (ec97860_2686_1_1321 I A ec_h0 ec_h2) (ec97860_2686_1_2198 I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2235 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) ec97860_2686_1_1865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1563 ec97860_2686_1_1865) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_1563 ec97860_2686_1_1865 Bool.false Bool.false (ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1538 Bool.false (nat_lit 198) (ec97860_2686_1_1994 n I A ec_h0 C ec97860_2686_1_816 ec97860_2686_1_169 ec97860_2686_1_1066 ec97860_2686_1_1015 (ec97860_2686_1_1993 n I A ec_h0 C ec97860_2686_1_783 ec97860_2686_1_1017 (nat_lit 594) (ec97860_2686_1_2195 n I A ec_h0 C)) (ec97860_2686_1_1987 n I A ec_h0 C ec97860_2686_1_83 ec97860_2686_1_979 (nat_lit 256) (ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_108 ec97860_2686_1_83 ec97860_2686_1_767 (ec97860_2686_1_2193 n I A ec_h0 C))) ec97860_2686_1_563))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2236 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1662 ec97860_2686_1_1726) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_1662 ec97860_2686_1_1726 Bool.false Bool.false (ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1647 Bool.false (nat_lit 5119) (ec97860_2686_1_1992 n I A ec_h0 C (ec97860_2686_1_98 n) (ec97860_2686_1_766 n) ec97860_2686_1_1203 ec97860_2686_1_1139 (ec97860_2686_1_1993 n I A ec_h0 C (ec97860_2686_1_37 n) ec97860_2686_1_1171 (nat_lit 10) (ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_696 (ec97860_2686_1_37 n) (ec97860_2686_1_1827 n I ec_h0) (ec97860_2686_1_2151 n I A ec_h0 C))) (ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_609 (ec97860_2686_1_766 n) (ec97860_2686_1_1783 I ec_h0) (ec97860_2686_1_2160 n I A ec_h0 C)) (ec97860_2686_1_564 n))) (ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1716 Bool.false (nat_lit 255) (ec97860_2686_1_1992 n I A ec_h0 C (ec97860_2686_1_454 I A C) (ec97860_2686_1_897 I A C) ec97860_2686_1_1274 ec97860_2686_1_1224 (ec97860_2686_1_1993 n I A ec_h0 C (ec97860_2686_1_396 I A C) ec97860_2686_1_1246 (nat_lit 20) (ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_797 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1927 n I A ec_h0 C) (ec97860_2686_1_1979 n I A ec_h0 C))) (ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_749 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1893 n I ec_h0) (ec97860_2686_1_2123 n I A ec_h0 C)) (ec97860_2686_1_746 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2237 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1977 n I A ec_h0 C) ec97860_2686_1_94 ec97860_2686_1_1188 → @Eq.{1} Real ec97860_2686_1_94 ec97860_2686_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1444 ec97860_2686_1_1188) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1992 n I A ec_h0 C ec97860_2686_1_511 ec97860_2686_1_94 ec97860_2686_1_1444 ec97860_2686_1_1188 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec97860_2686_1_1977 n I A ec_h0 C) ec97860_2686_1_178 ec97860_2686_1_83 ec97860_2686_1_920 ec97860_2686_1_965 (ec97860_2686_1_1993 n I A ec_h0 C ec97860_2686_1_85 ec97860_2686_1_870 (nat_lit 1) (ec97860_2686_1_1980 n I A ec_h0 C (nat_lit 1) ec97860_2686_1_85 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2414064)) (ec97860_2686_1_2211 n I A ec_h0 C))) (ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_108 ec97860_2686_1_83 ec97860_2686_1_767 (ec97860_2686_1_2193 n I A ec_h0 C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2238 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1048 ec97860_2686_1_1121) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1965 n I A ec_h2 C ec97860_2686_1_1048 ec97860_2686_1_1121 Bool.true Bool.false (ec97860_2686_1_1969 n I A ec_h2 C ec97860_2686_1_983 Bool.true (nat_lit 168637) (ec97860_2686_1_1970 n I A ec_h2 C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 (nat_lit 0) ec97860_2686_1_903 (ec97860_2686_1_1966 n I A ec_h2 C) (ec97860_2686_1_1962 n I A ec_h2 C ec97860_2686_1_38 ec97860_2686_1_160 ec97860_2686_1_388 (ec97860_2686_1_2197 n I A ec_h2 C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec97860_2686_1_1969 n I A ec_h2 C ec97860_2686_1_1064 Bool.false (nat_lit 50943) (ec97860_2686_1_1973 n I A ec_h2 C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_305 (nat_lit 0) ec97860_2686_1_1008 (ec97860_2686_1_1966 n I A ec_h2 C) (ec97860_2686_1_1962 n I A ec_h2 C ec97860_2686_1_207 ec97860_2686_1_305 ec97860_2686_1_1013 (ec97860_2686_1_2179 n I A ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2239 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec97860_2686_1_801 I A ec_h0 ec_h2) (ec97860_2686_1_332 A ec_h2 (ec97860_2686_1_263 I ec_h0)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1242 ec97860_2686_1_1729) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (ec97860_2686_1_801 I A ec_h0 ec_h2) (ec97860_2686_1_332 A ec_h2 (ec97860_2686_1_263 I ec_h0)) ec97860_2686_1_1242 ec97860_2686_1_1729 (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_722 (ec97860_2686_1_801 I A ec_h0 ec_h2) (ec97860_2686_1_1880 n I A C) (ec97860_2686_1_2173 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2071 n I A ec_h0 ec_h2 C (ec97860_2686_1_287 A ec_h2) (ec97860_2686_1_263 I ec_h0) ec97860_2686_1_1271 ec97860_2686_1_1290 (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_755 (ec97860_2686_1_287 A ec_h2) (ec97860_2686_1_1904 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2164 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_785 (ec97860_2686_1_263 I ec_h0) (ec97860_2686_1_1935 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2150 n I A ec_h0 ec_h2 C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2240 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 127)) ec97860_2686_1_1704) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1704 Bool.false (nat_lit 127) (ec97860_2686_1_2072 n I A ec_h0 ec_h2 C (ec97860_2686_1_454 I A C) (ec97860_2686_1_897 I A C) ec97860_2686_1_1255 ec97860_2686_1_1206 (ec97860_2686_1_2077 n I A ec_h0 ec_h2 C (ec97860_2686_1_396 I A C) ec97860_2686_1_1226 (nat_lit 20) (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_660 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1826 n I A C) (ec97860_2686_1_2187 n I A ec_h0 ec_h2 C))) (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_567 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1753 n) (ec97860_2686_1_2201 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_746 I A C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2241 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec97860_2686_1_766 n) (ec97860_2686_1_396 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1146 ec97860_2686_1_1230) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2074 n I A ec_h0 ec_h2 C (ec97860_2686_1_766 n) (ec97860_2686_1_396 I A C) ec97860_2686_1_1146 ec97860_2686_1_1230 (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_376 (ec97860_2686_1_766 n) ec97860_2686_1_1507 (ec97860_2686_1_2219 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_660 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1826 n I A C) (ec97860_2686_1_2187 n I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2242 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.mul (Nat.succ (nat_lit 255)) ec97860_2686_1_1603) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1969 n I A ec_h2 C ec97860_2686_1_1603 Bool.false (nat_lit 255) (ec97860_2686_1_2232 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2243 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 2)) ec97860_2686_1_1371) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2038 I A ec_h0 ec_h2 C ec97860_2686_1_1371 Bool.false (nat_lit 2) (ec97860_2686_1_2233 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2244 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1062 ec97860_2686_1_1159) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1994 n I A ec_h0 C (ec97860_2686_1_263 I ec_h0) (ec97860_2686_1_37 n) ec97860_2686_1_1062 ec97860_2686_1_1159 (ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_370 (ec97860_2686_1_263 I ec_h0) ec97860_2686_1_1517 (ec97860_2686_1_2176 n I A ec_h0 C)) (ec97860_2686_1_2159 n I A ec_h0 C) (ec97860_2686_1_2208 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2245 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_801 I A ec_h0 ec_h2) ec97860_2686_1_814) (Nat.add ec97860_2686_1_1254 ec97860_2686_1_1144) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2071 n I A ec_h0 ec_h2 C (ec97860_2686_1_801 I A ec_h0 ec_h2) ec97860_2686_1_814 ec97860_2686_1_1254 ec97860_2686_1_1144 (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_722 (ec97860_2686_1_801 I A ec_h0 ec_h2) (ec97860_2686_1_1880 n I A C) (ec97860_2686_1_2173 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2075 n I A ec_h0 ec_h2 C ec97860_2686_1_783 ec97860_2686_1_1093 (nat_lit 2) (ec97860_2686_1_2225 n I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2248 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) ec97860_2686_1_1567 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1640 ec97860_2686_1_1567) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1965 n I A ec_h2 C ec97860_2686_1_1640 ec97860_2686_1_1567 Bool.false Bool.true (ec97860_2686_1_2242 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2249 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2414064) ec97860_2686_1_836 (Nat.add (Nat.add ec97860_2686_1_2043 ec97860_2686_1_2093) (Nat.mul (Nat.succ n_1) (Nat.add ec97860_2686_1_1223 (Nat.add ec97860_2686_1_1070 ec97860_2686_1_1057))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C)) (Nat.add ec97860_2686_1_2043 ec97860_2686_1_2093) Bool.true → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_1046 I ec_h0) (ec97860_2686_1_897 I A C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C) (Nat.add ec97860_2686_1_2043 ec97860_2686_1_2093) (ec97860_2686_1_1046 I ec_h0) (ec97860_2686_1_897 I A C) (Nat.add ec97860_2686_1_1070 ec97860_2686_1_1057) ec97860_2686_1_1223 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_2686_1_1977 n I A ec_h0 C) (ec97860_2686_1_263 I ec_h0) ec97860_2686_1_814 ec97860_2686_1_1070 ec97860_2686_1_1057 (ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_370 (ec97860_2686_1_263 I ec_h0) ec97860_2686_1_1517 (ec97860_2686_1_2176 n I A ec_h0 C)) (ec97860_2686_1_1987 n I A ec_h0 C ec97860_2686_1_783 ec97860_2686_1_1008 (nat_lit 2) (ec97860_2686_1_2194 n I A ec_h0 C))) (ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_749 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1893 n I ec_h0) (ec97860_2686_1_2123 n I A ec_h0 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2250 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2414064) ec97860_2686_1_836 (Nat.add (Nat.add ec97860_2686_1_2043 ec97860_2686_1_2093) (Nat.mul (Nat.succ (nat_lit 255)) (Nat.add ec97860_2686_1_1223 (Nat.add ec97860_2686_1_1070 ec97860_2686_1_1057))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C)) (Nat.add ec97860_2686_1_2043 ec97860_2686_1_2093) Bool.true → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_1046 I ec_h0) (ec97860_2686_1_897 I A C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2249 n I A ec_h0 C (nat_lit 255)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2251 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1957 n I A ec_h0 C)) (Nat.add ec97860_2686_1_2043 ec97860_2686_1_2093) Bool.true → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_1046 I ec_h0) (ec97860_2686_1_897 I A C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2250 n I A ec_h0 C (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2252 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.mul (Nat.succ (nat_lit 255)) ec97860_2686_1_1599) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1599 Bool.false (nat_lit 255) (ec97860_2686_1_2244 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2261 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec97860_2686_1_94 ec97860_2686_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1444 ec97860_2686_1_1188) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1973 n I A ec_h2 C ec97860_2686_1_511 ec97860_2686_1_94 ec97860_2686_1_1444 ec97860_2686_1_1188 (ec97860_2686_1_1972 n I A ec_h2 C ec97860_2686_1_178 ec97860_2686_1_83 ec97860_2686_1_920 ec97860_2686_1_965 (ec97860_2686_1_1974 n I A ec_h2 C ec97860_2686_1_85 ec97860_2686_1_870 (nat_lit 1) (ec97860_2686_1_1960 n I A ec_h2 C (nat_lit 1) ec97860_2686_1_85 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2414064)) (ec97860_2686_1_2203 n I A ec_h2 C))) (ec97860_2686_1_1960 n I A ec_h2 C ec97860_2686_1_108 ec97860_2686_1_83 ec97860_2686_1_767 (ec97860_2686_1_2191 n I A ec_h2 C))) (ec97860_2686_1_1962 n I A ec_h2 C ec97860_2686_1_737 ec97860_2686_1_94 (ec97860_2686_1_1849 n A ec_h2) (ec97860_2686_1_2140 n I A ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2263 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1444 ec97860_2686_1_1188) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2261 n I A ec_h2 C ec97860_2686_1_559

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2265 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) ec97860_2686_1_1048 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1613 ec97860_2686_1_1048) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_1613 ec97860_2686_1_1048 Bool.false Bool.true (ec97860_2686_1_2252 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2266 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1373 n) (Nat.add ec97860_2686_1_874 ec97860_2686_1_950) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1373 n) ec97860_2686_1_874 ec97860_2686_1_950 Bool.false Bool.false (ec97860_2686_1_1456 n ec97860_2686_1_259 ec97860_2686_1_829 ec97860_2686_1_471 ec97860_2686_1_570 (ec97860_2686_1_1445 n ec97860_2686_1_160 ec97860_2686_1_323 (nat_lit 425) (ec97860_2686_1_1391 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec97860_2686_1_1938 n))) (ec97860_2686_1_1436 n ec97860_2686_1_790 ec97860_2686_1_453 (nat_lit 128) (ec97860_2686_1_1385 n ec97860_2686_1_18 ec97860_2686_1_790 ec97860_2686_1_448 (ec97860_2686_1_1851 n))) (ec97860_2686_1_2129 (ec97860_2686_1_1786 (ec97860_2686_1_2111 (ec97860_2686_1_432 ec97860_2686_1_1236 (Nat.add ec97860_2686_1_940 ec97860_2686_1_1677) ec97860_2686_1_259 ec97860_2686_1_168 ec97860_2686_1_579 (Nat.mul (nat_lit 128) ec97860_2686_1_730) (ec97860_2686_1_1401 ec97860_2686_1_160 ec97860_2686_1_508 (nat_lit 425) (ec97860_2686_1_1366 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec97860_2686_1_2012)) (ec97860_2686_1_1375 ec97860_2686_1_94 ec97860_2686_1_730 (nat_lit 128) (ec97860_2686_1_1330 ec97860_2686_1_182 ec97860_2686_1_94 ec97860_2686_1_1024 ec97860_2686_1_1335)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec97860_2686_1_1415 ec97860_2686_1_940 ec97860_2686_1_1677 Bool.false Bool.false (ec97860_2686_1_1418 ec97860_2686_1_878 Bool.false (nat_lit 127) (ec97860_2686_1_1414 ec97860_2686_1_160 ec97860_2686_1_85 ec97860_2686_1_523 ec97860_2686_1_643 ec97860_2686_1_2061 (ec97860_2686_1_1366 ec97860_2686_1_51 ec97860_2686_1_85 ec97860_2686_1_509 ec97860_2686_1_1920) ec97860_2686_1_1798)) (ec97860_2686_1_1415 ec97860_2686_1_1030 ec97860_2686_1_1318 Bool.false Bool.false (ec97860_2686_1_1414 ec97860_2686_1_280 ec97860_2686_1_177 ec97860_2686_1_591 ec97860_2686_1_735 (ec97860_2686_1_1375 ec97860_2686_1_160 ec97860_2686_1_523 (nat_lit 297) ec97860_2686_1_2061) (ec97860_2686_1_1401 ec97860_2686_1_83 ec97860_2686_1_676 (nat_lit 128) (ec97860_2686_1_1366 ec97860_2686_1_103 ec97860_2686_1_83 ec97860_2686_1_764 ec97860_2686_1_1829)) ec97860_2686_1_2162) (ec97860_2686_1_1418 ec97860_2686_1_1296 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec97860_2686_1_1342 ec97860_2686_1_511 ec97860_2686_1_94 ec97860_2686_1_1026 ec97860_2686_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec97860_2686_1_1342 ec97860_2686_1_178 ec97860_2686_1_83 ec97860_2686_1_690 ec97860_2686_1_656 (ec97860_2686_1_1375 ec97860_2686_1_85 ec97860_2686_1_615 (nat_lit 1) (ec97860_2686_1_1330 ec97860_2686_1_51 ec97860_2686_1_85 ec97860_2686_1_509 ec97860_2686_1_1920)) (ec97860_2686_1_1330 ec97860_2686_1_103 ec97860_2686_1_83 ec97860_2686_1_764 ec97860_2686_1_1829)) (ec97860_2686_1_1366 ec97860_2686_1_182 ec97860_2686_1_94 ec97860_2686_1_1024 ec97860_2686_1_1335) ec97860_2686_1_559)))))) ec97860_2686_1_2105))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1373 n) ec97860_2686_1_886 Bool.false (nat_lit 127) (ec97860_2686_1_1456 n ec97860_2686_1_790 (ec97860_2686_1_37 n) ec97860_2686_1_466 ec97860_2686_1_625 (ec97860_2686_1_1391 n ec97860_2686_1_18 ec97860_2686_1_790 ec97860_2686_1_448 (ec97860_2686_1_1851 n)) (ec97860_2686_1_1385 n ec97860_2686_1_136 (ec97860_2686_1_37 n) ec97860_2686_1_1145 (ec97860_2686_1_1398 n)) (ec97860_2686_1_2136 n c H I A ec_h0 ec_h2 C h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2267 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1253 I A ec_h0 ec_h2) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1190 ec97860_2686_1_1304) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2037 I A ec_h0 ec_h2 C (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1253 I A ec_h0 ec_h2) ec97860_2686_1_1190 ec97860_2686_1_1304 (ec97860_2686_1_2031 I A ec_h0 ec_h2 C ec97860_2686_1_762 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1939 I A ec_h0 ec_h2 C) (ec97860_2686_1_2028 I A ec_h0 ec_h2 C)) (ec97860_2686_1_2234 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2268 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1190 ec97860_2686_1_1304) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2267 I A ec_h0 ec_h2 C (ec97860_2686_1_1161 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2270 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1146 ec97860_2686_1_1230) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2241 n I A ec_h0 ec_h2 C (ec97860_2686_1_2138 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2271 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec97860_2686_1_766 n) (ec97860_2686_1_98 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1195 ec97860_2686_1_1141) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2072 n I A ec_h0 ec_h2 C (ec97860_2686_1_98 n) (ec97860_2686_1_766 n) ec97860_2686_1_1195 ec97860_2686_1_1141 (ec97860_2686_1_2077 n I A ec_h0 ec_h2 C (ec97860_2686_1_37 n) ec97860_2686_1_1169 (nat_lit 10) (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_478 (ec97860_2686_1_37 n) (ec97860_2686_1_1719 n) (ec97860_2686_1_2212 n I A ec_h0 ec_h2 C))) (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_376 (ec97860_2686_1_766 n) ec97860_2686_1_1507 (ec97860_2686_1_2219 n I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2272 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec97860_2686_1_283 ec97860_2686_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_966 ec97860_2686_1_960) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2056 n I A ec_h0 ec_h2 C ec97860_2686_1_283 ec97860_2686_1_235 ec97860_2686_1_966 ec97860_2686_1_960 (ec97860_2686_1_2047 n I A ec_h0 ec_h2 C ec97860_2686_1_123 ec97860_2686_1_283 (ec97860_2686_1_1314 I A ec_h0 ec_h2) (ec97860_2686_1_2216 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2081 n I A ec_h0 ec_h2 C (nat_lit 4) (ec97860_2686_1_2223 n I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2273 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.mul (Nat.succ (nat_lit 50943)) ec97860_2686_1_1737) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1969 n I A ec_h2 C ec97860_2686_1_1737 Bool.false (nat_lit 50943) (ec97860_2686_1_2263 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2274 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1195 ec97860_2686_1_1141) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2271 n I A ec_h0 ec_h2 C (ec97860_2686_1_564 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2275 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_966 ec97860_2686_1_960) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2272 n I A ec_h0 ec_h2 C ec97860_2686_1_841

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2276 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_1123 I A ec_h0 ec_h2) ec97860_2686_1_283) (Nat.add ec97860_2686_1_862 ec97860_2686_1_959) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2052 n I A ec_h0 ec_h2 C (ec97860_2686_1_1123 I A ec_h0 ec_h2) ec97860_2686_1_283 ec97860_2686_1_862 ec97860_2686_1_959 (ec97860_2686_1_2224 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2046 n I A ec_h0 ec_h2 C ec97860_2686_1_123 ec97860_2686_1_283 (ec97860_2686_1_1314 I A ec_h0 ec_h2) (ec97860_2686_1_2216 n I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2279 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec97860_2686_1_94 ec97860_2686_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1444 ec97860_2686_1_1188) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2237 n I A ec_h0 C (ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_737 ec97860_2686_1_94 (ec97860_2686_1_1869 n I ec_h0) (ec97860_2686_1_2141 n I A ec_h0 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2280 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1444 ec97860_2686_1_1188) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2279 n I A ec_h0 C ec97860_2686_1_559

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2281 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 2)) ec97860_2686_1_1722) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2038 I A ec_h0 ec_h2 C ec97860_2686_1_1722 Bool.false (nat_lit 2) (ec97860_2686_1_2268 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2282 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 2559)) ec97860_2686_1_1658) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1658 Bool.false (nat_lit 2559) (ec97860_2686_1_2270 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2288 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec97860_2686_1_1123 I A ec_h0 ec_h2) (ec97860_2686_1_1073 I A ec_h0 ec_h2) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_821 ec97860_2686_1_1543) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2037 I A ec_h0 ec_h2 C (ec97860_2686_1_1123 I A ec_h0 ec_h2) (ec97860_2686_1_1073 I A ec_h0 ec_h2) ec97860_2686_1_821 ec97860_2686_1_1543 (ec97860_2686_1_2031 I A ec_h0 ec_h2 C (nat_lit 1) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206596)) (ec97860_2686_1_2214 I A ec_h0 ec_h2 C)) (ec97860_2686_1_2034 I A ec_h0 ec_h2 C (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_157 A ec_h2) ec97860_2686_1_984 ec97860_2686_1_1128 (ec97860_2686_1_2029 I A ec_h0 ec_h2 C ec97860_2686_1_191 (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_1546 I A ec_h0 ec_h2) (ec97860_2686_1_2186 I A ec_h0 ec_h2 C)) (ec97860_2686_1_2029 I A ec_h0 ec_h2 C ec97860_2686_1_698 (ec97860_2686_1_157 A ec_h2) (ec97860_2686_1_1888 I A ec_h0 ec_h2) (ec97860_2686_1_2145 I A ec_h0 ec_h2 C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2289 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 2559)) ec97860_2686_1_1642) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1642 Bool.false (nat_lit 2559) (ec97860_2686_1_2274 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2290 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_821 ec97860_2686_1_1543) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2288 I A ec_h0 ec_h2 C (ec97860_2686_1_921 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2291 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_259 (ec97860_2686_1_113 n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_381 (ec97860_2686_1_1275 n) ec97860_2686_1_1326 ec97860_2686_1_259 (ec97860_2686_1_113 n) ec97860_2686_1_548 ec97860_2686_1_672 (ec97860_2686_1_1436 n ec97860_2686_1_160 ec97860_2686_1_316 (nat_lit 425) (ec97860_2686_1_1385 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec97860_2686_1_1938 n))) (ec97860_2686_1_1445 n (ec97860_2686_1_37 n) ec97860_2686_1_602 (nat_lit 128) (ec97860_2686_1_1391 n ec97860_2686_1_136 (ec97860_2686_1_37 n) ec97860_2686_1_1145 (ec97860_2686_1_1398 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec97860_2686_1_2266 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2292 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) ec97860_2686_1_1810 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1745 ec97860_2686_1_1810) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1965 n I A ec_h2 C ec97860_2686_1_1745 ec97860_2686_1_1810 Bool.false Bool.false (ec97860_2686_1_2273 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2293 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) ec97860_2686_1_1760 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1483 ec97860_2686_1_1760) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2058 n I A ec_h0 ec_h2 C ec97860_2686_1_1483 ec97860_2686_1_1760 Bool.false Bool.false (ec97860_2686_1_2275 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2294 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.mul (Nat.succ (nat_lit 50943)) ec97860_2686_1_1737) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1737 Bool.false (nat_lit 50943) (ec97860_2686_1_2280 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2295 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1295 ec97860_2686_1_1157) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2074 n I A ec_h0 ec_h2 C (ec97860_2686_1_263 I ec_h0) (ec97860_2686_1_37 n) ec97860_2686_1_1295 ec97860_2686_1_1157 (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_785 (ec97860_2686_1_263 I ec_h0) (ec97860_2686_1_1935 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2150 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2218 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2208 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2296 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) ec97860_2686_1_1838 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1727 ec97860_2686_1_1838) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2036 I A ec_h0 ec_h2 C ec97860_2686_1_1727 ec97860_2686_1_1838 Bool.false Bool.false (ec97860_2686_1_2281 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2298 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 3)) ec97860_2686_1_1715) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2038 I A ec_h0 ec_h2 C ec97860_2686_1_1715 Bool.false (nat_lit 3) (ec97860_2686_1_2290 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2301 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_1714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1660 ec97860_2686_1_1714) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1660 ec97860_2686_1_1714 Bool.false Bool.false (ec97860_2686_1_2289 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2304 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) ec97860_2686_1_1504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1745 ec97860_2686_1_1504) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_1745 ec97860_2686_1_1504 Bool.false Bool.false (ec97860_2686_1_2294 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2310 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_440 ec97860_2686_1_679) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2109 n (ec97860_2686_1_2291 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2315 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_835 I A ec_h0 ec_h2) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1018 ec97860_2686_1_1596) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2056 n I A ec_h0 ec_h2 C (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_835 I A ec_h0 ec_h2) ec97860_2686_1_1018 ec97860_2686_1_1596 (ec97860_2686_1_2047 n I A ec_h0 ec_h2 C ec97860_2686_1_221 (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_1544 I A ec_h0 ec_h2) (ec97860_2686_1_2204 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2052 n I A ec_h0 ec_h2 C (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_709 I A ec_h0 ec_h2) ec97860_2686_1_1164 ec97860_2686_1_1049 (ec97860_2686_1_2046 n I A ec_h0 ec_h2 C ec97860_2686_1_682 (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_1881 n I A ec_h0 ec_h2) (ec97860_2686_1_2158 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2046 n I A ec_h0 ec_h2 C ec97860_2686_1_403 (ec97860_2686_1_709 I A ec_h0 ec_h2) (ec97860_2686_1_1743 I A ec_h0 ec_h2) (ec97860_2686_1_2196 n I A ec_h0 ec_h2 C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2316 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 127)) ec97860_2686_1_1710) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1710 Bool.false (nat_lit 127) (ec97860_2686_1_2295 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2317 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1018 ec97860_2686_1_1596) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2315 n I A ec_h0 ec_h2 C (ec97860_2686_1_728 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2318 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.mul (Nat.succ (nat_lit 9)) ec97860_2686_1_924) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1682 n (ec97860_2686_1_2310 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2321 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) ec97860_2686_1_1000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_992 ec97860_2686_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1797 n (ec97860_2686_1_2318 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2322 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1266 ec97860_2686_1_1157) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2074 n I A ec_h0 ec_h2 C (ec97860_2686_1_287 A ec_h2) (ec97860_2686_1_37 n) ec97860_2686_1_1266 ec97860_2686_1_1157 (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_755 (ec97860_2686_1_287 A ec_h2) (ec97860_2686_1_1904 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2164 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2218 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2209 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2323 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) ec97860_2686_1_1476 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1723 ec97860_2686_1_1476) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2036 I A ec_h0 ec_h2 C ec97860_2686_1_1723 ec97860_2686_1_1476 Bool.false Bool.false (ec97860_2686_1_2298 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2325 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1253 I A ec_h0 ec_h2) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1245 ec97860_2686_1_1348) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2056 n I A ec_h0 ec_h2 C (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1253 I A ec_h0 ec_h2) ec97860_2686_1_1245 ec97860_2686_1_1348 (ec97860_2686_1_2047 n I A ec_h0 ec_h2 C ec97860_2686_1_794 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1954 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2051 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2276 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2326 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1245 ec97860_2686_1_1348) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2325 n I A ec_h0 ec_h2 C (ec97860_2686_1_1161 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2327 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec97860_2686_1_85 ec97860_2686_1_783 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1103 ec97860_2686_1_1019) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2072 n I A ec_h0 ec_h2 C ec97860_2686_1_783 ec97860_2686_1_85 ec97860_2686_1_1103 ec97860_2686_1_1019 (ec97860_2686_1_2226 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_76 ec97860_2686_1_85 ec97860_2686_1_479 (ec97860_2686_1_2228 n I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2328 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1103 ec97860_2686_1_1019) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2327 n I A ec_h0 ec_h2 C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2329 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 3)) ec97860_2686_1_1751) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2055 n I A ec_h0 ec_h2 C ec97860_2686_1_1751 Bool.false (nat_lit 3) (ec97860_2686_1_2317 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2330 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1641 ec97860_2686_1_1689) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_1641 ec97860_2686_1_1689 Bool.false Bool.false (ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1603 Bool.false (nat_lit 50943) (ec97860_2686_1_1994 n I A ec_h0 C ec97860_2686_1_790 (ec97860_2686_1_37 n) ec97860_2686_1_1112 ec97860_2686_1_1159 (ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_431 ec97860_2686_1_790 (ec97860_2686_1_1652 I ec_h0) (ec97860_2686_1_2169 n I A ec_h0 C)) (ec97860_2686_1_2159 n I A ec_h0 C) (ec97860_2686_1_2136 n c H I A ec_h0 ec_h2 C h))) (ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1672 Bool.false (nat_lit 5119) (ec97860_2686_1_1994 n I A ec_h0 C (ec97860_2686_1_766 n) (ec97860_2686_1_396 I A C) ec97860_2686_1_1147 ec97860_2686_1_1241 (ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_609 (ec97860_2686_1_766 n) (ec97860_2686_1_1783 I ec_h0) (ec97860_2686_1_2160 n I A ec_h0 C)) (ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_797 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1927 n I A ec_h0 C) (ec97860_2686_1_1979 n I A ec_h0 C)) (ec97860_2686_1_2138 n c H I A ec_h0 ec_h2 C h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2331 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 127)) ec97860_2686_1_1705) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1705 Bool.false (nat_lit 127) (ec97860_2686_1_2322 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2335 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_992 ec97860_2686_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2321 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2107 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2336 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec97860_2686_1_783 ec97860_2686_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_971 ec97860_2686_1_1093) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2072 n I A ec_h0 ec_h2 C ec97860_2686_1_160 ec97860_2686_1_783 ec97860_2686_1_971 ec97860_2686_1_1093 (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1202608)) (ec97860_2686_1_2229 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2225 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2339 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_971 ec97860_2686_1_1093) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2336 n I A ec_h0 ec_h2 C ec97860_2686_1_1040

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2340 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 25343)) ec97860_2686_1_1555) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1555 Bool.false (nat_lit 25343) (ec97860_2686_1_2328 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2341 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec97860_2686_1_816 ec97860_2686_1_169 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1138 ec97860_2686_1_1100) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2074 n I A ec_h0 ec_h2 C ec97860_2686_1_816 ec97860_2686_1_169 ec97860_2686_1_1138 ec97860_2686_1_1100 (ec97860_2686_1_2077 n I A ec_h0 ec_h2 C ec97860_2686_1_783 ec97860_2686_1_1103 (nat_lit 594) (ec97860_2686_1_2226 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2075 n I A ec_h0 ec_h2 C ec97860_2686_1_83 ec97860_2686_1_1074 (nat_lit 256) (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_143 ec97860_2686_1_83 ec97860_2686_1_780 (ec97860_2686_1_2227 n I A ec_h0 ec_h2 C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2342 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1138 ec97860_2686_1_1100) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2341 n I A ec_h0 ec_h2 C ec97860_2686_1_563

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2343 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec97860_2686_1_1123 I A ec_h0 ec_h2) (ec97860_2686_1_1073 I A ec_h0 ec_h2) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_872 ec97860_2686_1_1595) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2056 n I A ec_h0 ec_h2 C (ec97860_2686_1_1123 I A ec_h0 ec_h2) (ec97860_2686_1_1073 I A ec_h0 ec_h2) ec97860_2686_1_872 ec97860_2686_1_1595 (ec97860_2686_1_2047 n I A ec_h0 ec_h2 C (nat_lit 1) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619532)) (ec97860_2686_1_2222 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2052 n I A ec_h0 ec_h2 C (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_157 A ec_h2) ec97860_2686_1_1029 ec97860_2686_1_1204 (ec97860_2686_1_2046 n I A ec_h0 ec_h2 C ec97860_2686_1_221 (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_1544 I A ec_h0 ec_h2) (ec97860_2686_1_2204 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2046 n I A ec_h0 ec_h2 C ec97860_2686_1_717 (ec97860_2686_1_157 A ec_h2) (ec97860_2686_1_1899 n I A ec_h0 ec_h2) (ec97860_2686_1_2147 n I A ec_h0 ec_h2 C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2344 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_1718 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1711 ec97860_2686_1_1718) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1711 ec97860_2686_1_1718 Bool.false Bool.false (ec97860_2686_1_2331 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2345 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_872 ec97860_2686_1_1595) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2343 n I A ec_h0 ec_h2 C (ec97860_2686_1_921 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2348 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec97860_2686_1_178 ec97860_2686_1_83)) (Nat.add ec97860_2686_1_1075 ec97860_2686_1_1065) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_178 ec97860_2686_1_83 ec97860_2686_1_1075 ec97860_2686_1_1065 (ec97860_2686_1_2077 n I A ec_h0 ec_h2 C ec97860_2686_1_85 ec97860_2686_1_1022 (nat_lit 1) (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_76 ec97860_2686_1_85 ec97860_2686_1_479 (ec97860_2686_1_2228 n I A ec_h0 ec_h2 C))) (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_143 ec97860_2686_1_83 ec97860_2686_1_780 (ec97860_2686_1_2227 n I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2349 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 83893)) ec97860_2686_1_1536) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1536 Bool.false (nat_lit 83893) (ec97860_2686_1_2339 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2350 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 98)) ec97860_2686_1_1597) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1597 Bool.false (nat_lit 98) (ec97860_2686_1_2342 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2352 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_1885 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1574 ec97860_2686_1_1885) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1574 ec97860_2686_1_1885 Bool.false Bool.false (ec97860_2686_1_2340 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2355 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 3)) ec97860_2686_1_1738) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2055 n I A ec_h0 ec_h2 C ec97860_2686_1_1738 Bool.false (nat_lit 3) (ec97860_2686_1_2345 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2356 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_244 (ec97860_2686_1_802 n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2126 n (ec97860_2686_1_2335 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2357 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_94 ec97860_2686_1_1324 → @Eq.{1} Real ec97860_2686_1_94 ec97860_2686_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1558 ec97860_2686_1_1324) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2072 n I A ec_h0 ec_h2 C ec97860_2686_1_511 ec97860_2686_1_94 ec97860_2686_1_1558 ec97860_2686_1_1324 (ec97860_2686_1_2348 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2359 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_1747 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1612 ec97860_2686_1_1747) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1612 ec97860_2686_1_1747 Bool.false Bool.true (ec97860_2686_1_2350 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2360 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) ec97860_2686_1_1867 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1744 ec97860_2686_1_1867) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2058 n I A ec_h0 ec_h2 C ec97860_2686_1_1744 ec97860_2686_1_1867 Bool.false Bool.false (ec97860_2686_1_2355 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2365 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.add ec97860_2686_1_426 ec97860_2686_1_623) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2127 n I A C (ec97860_2686_1_2356 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2367 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) ec97860_2686_1_951 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.add ec97860_2686_1_854 ec97860_2686_1_951) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1790 n I A C (ec97860_2686_1_2365 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2369 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec97860_2686_1_94 ec97860_2686_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1558 ec97860_2686_1_1324) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2357 n I A ec_h0 ec_h2 C (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_869 ec97860_2686_1_94 (ec97860_2686_1_2023 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2069 n I A ec_h0 ec_h2 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2370 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1558 ec97860_2686_1_1324) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2369 n I A ec_h0 ec_h2 C ec97860_2686_1_559

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2371 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec97860_2686_1_897 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_801 I A ec_h0 ec_h2) ec97860_2686_1_814) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1187 ec97860_2686_1_1670) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2074 n I A ec_h0 ec_h2 C (ec97860_2686_1_897 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_801 I A ec_h0 ec_h2) ec97860_2686_1_814) ec97860_2686_1_1187 ec97860_2686_1_1670 (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_567 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1753 n) (ec97860_2686_1_2201 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2245 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2372 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 25343)) ec97860_2686_1_1799) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1799 Bool.false (nat_lit 25343) (ec97860_2686_1_2370 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2374 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1613 ec97860_2686_1_1048) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2265 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_983 Bool.true (nat_lit 168637) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1977 n I A ec_h0 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 (nat_lit 0) ec97860_2686_1_903 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_2686_1_1977 n I A ec_h0 C)) (ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_38 ec97860_2686_1_160 ec97860_2686_1_388 (ec97860_2686_1_2202 n I A ec_h0 C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2382 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) ec97860_2686_1_1929 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1762 ec97860_2686_1_1929) (Bool.or Bool.true Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_1762 ec97860_2686_1_1929 Bool.true Bool.false (ec97860_2686_1_2374 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2383 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1512 n I A C) (Nat.add ec97860_2686_1_854 ec97860_2686_1_951) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2367 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2153 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2385 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1520 ec97860_2686_1_1573) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1965 n I A ec_h2 C ec97860_2686_1_1520 ec97860_2686_1_1573 Bool.false Bool.false (ec97860_2686_1_1969 n I A ec_h2 C ec97860_2686_1_1486 Bool.false (nat_lit 50943) (ec97860_2686_1_1973 n I A ec_h2 C ec97860_2686_1_783 ec97860_2686_1_85 ec97860_2686_1_1062 ec97860_2686_1_880 (ec97860_2686_1_2178 n I A ec_h2 C) (ec97860_2686_1_1962 n I A ec_h2 C (nat_lit 1) ec97860_2686_1_85 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2414064)) (ec97860_2686_1_2203 n I A ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec97860_2686_1_1969 n I A ec_h2 C ec97860_2686_1_1549 Bool.false (nat_lit 198) (ec97860_2686_1_1967 n I A ec_h2 C ec97860_2686_1_816 ec97860_2686_1_169 ec97860_2686_1_1110 ec97860_2686_1_1015 (ec97860_2686_1_1974 n I A ec_h2 C ec97860_2686_1_783 ec97860_2686_1_1062 (nat_lit 594) (ec97860_2686_1_2178 n I A ec_h2 C)) (ec97860_2686_1_1968 n I A ec_h2 C ec97860_2686_1_83 ec97860_2686_1_979 (nat_lit 256) (ec97860_2686_1_1962 n I A ec_h2 C ec97860_2686_1_108 ec97860_2686_1_83 ec97860_2686_1_767 (ec97860_2686_1_2191 n I A ec_h2 C))) ec97860_2686_1_563))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2391 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_244 (ec97860_2686_1_490 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2121 n I A C (ec97860_2686_1_2383 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2392 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1535 ec97860_2686_1_1882) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1965 n I A ec_h2 C ec97860_2686_1_1535 ec97860_2686_1_1882 Bool.false Bool.false (ec97860_2686_1_1969 n I A ec_h2 C ec97860_2686_1_1518 Bool.false (nat_lit 168637) (ec97860_2686_1_1973 n I A ec_h2 C ec97860_2686_1_160 ec97860_2686_1_783 ec97860_2686_1_909 ec97860_2686_1_1070 (ec97860_2686_1_1960 n I A ec_h2 C ec97860_2686_1_38 ec97860_2686_1_160 ec97860_2686_1_388 (ec97860_2686_1_2197 n I A ec_h2 C)) (ec97860_2686_1_2180 n I A ec_h2 C) ec97860_2686_1_1040)) (ec97860_2686_1_1965 n I A ec_h2 C ec97860_2686_1_1662 ec97860_2686_1_1726 Bool.false Bool.false (ec97860_2686_1_1969 n I A ec_h2 C ec97860_2686_1_1647 Bool.false (nat_lit 5119) (ec97860_2686_1_1973 n I A ec_h2 C (ec97860_2686_1_98 n) (ec97860_2686_1_766 n) ec97860_2686_1_1203 ec97860_2686_1_1139 (ec97860_2686_1_1974 n I A ec_h2 C (ec97860_2686_1_37 n) ec97860_2686_1_1171 (nat_lit 10) (ec97860_2686_1_1960 n I A ec_h2 C ec97860_2686_1_696 (ec97860_2686_1_37 n) (ec97860_2686_1_1816 n A ec_h2) (ec97860_2686_1_2149 n I A ec_h2 C))) (ec97860_2686_1_1962 n I A ec_h2 C ec97860_2686_1_609 (ec97860_2686_1_766 n) (ec97860_2686_1_1741 A ec_h2) (ec97860_2686_1_2157 n I A ec_h2 C)) (ec97860_2686_1_564 n))) (ec97860_2686_1_1969 n I A ec_h2 C ec97860_2686_1_1716 Bool.false (nat_lit 255) (ec97860_2686_1_1973 n I A ec_h2 C (ec97860_2686_1_454 I A C) (ec97860_2686_1_897 I A C) ec97860_2686_1_1274 ec97860_2686_1_1224 (ec97860_2686_1_1974 n I A ec_h2 C (ec97860_2686_1_396 I A C) ec97860_2686_1_1246 (nat_lit 20) (ec97860_2686_1_1960 n I A ec_h2 C ec97860_2686_1_797 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1909 n I A ec_h2 C) (ec97860_2686_1_1964 n I A ec_h2 C))) (ec97860_2686_1_1962 n I A ec_h2 C ec97860_2686_1_749 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1884 n A ec_h2) (ec97860_2686_1_2118 n I A ec_h2 C)) (ec97860_2686_1_746 I A C))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2397 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.add ec97860_2686_1_517 ec97860_2686_1_678) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2122 I A C (ec97860_2686_1_2391 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2399 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1552 I A C) (Nat.mul (Nat.succ (nat_lit 19)) ec97860_2686_1_905) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1728 I A C (ec97860_2686_1_2397 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2403 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1523 ec97860_2686_1_1882) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_1523 ec97860_2686_1_1882 Bool.false Bool.false (ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1484 Bool.false (nat_lit 168637) (ec97860_2686_1_1992 n I A ec_h0 C ec97860_2686_1_160 ec97860_2686_1_783 ec97860_2686_1_909 ec97860_2686_1_1008 (ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_38 ec97860_2686_1_160 ec97860_2686_1_388 (ec97860_2686_1_2202 n I A ec_h0 C)) (ec97860_2686_1_2194 n I A ec_h0 C) ec97860_2686_1_1040)) (ec97860_2686_1_2236 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2410 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1666 ec97860_2686_1_1740) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2058 n I A ec_h0 ec_h2 C ec97860_2686_1_1666 ec97860_2686_1_1740 Bool.false Bool.false (ec97860_2686_1_2055 n I A ec_h0 ec_h2 C ec97860_2686_1_1644 Bool.false (nat_lit 3) (ec97860_2686_1_2053 n I A ec_h0 ec_h2 C (ec97860_2686_1_157 A ec_h2) n ec97860_2686_1_1201 ec97860_2686_1_1142 (ec97860_2686_1_2047 n I A ec_h0 ec_h2 C ec97860_2686_1_717 (ec97860_2686_1_157 A ec_h2) (ec97860_2686_1_1899 n I A ec_h0 ec_h2) (ec97860_2686_1_2147 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2182 n I A ec_h0 ec_h2 C) (ec97860_2686_1_1094 n c H I A ec_h0 ec_h2 C h))) (ec97860_2686_1_2326 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2411 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1640 ec97860_2686_1_1567) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2248 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2238 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2412 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1758 ec97860_2686_1_1801) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1758 ec97860_2686_1_1801 Bool.false Bool.false (ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1750 Bool.false (nat_lit 25343) (ec97860_2686_1_2072 n I A ec_h0 ec_h2 C ec97860_2686_1_94 ec97860_2686_1_790 ec97860_2686_1_1322 ec97860_2686_1_1305 (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_869 ec97860_2686_1_94 (ec97860_2686_1_2023 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2069 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C ec97860_2686_1_826 ec97860_2686_1_790 (ec97860_2686_1_1959 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2134 n I A ec_h0 ec_h2 C)) ec97860_2686_1_896)) (ec97860_2686_1_2372 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2416 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) ec97860_2686_1_1931 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1825 ec97860_2686_1_1931) (Bool.or Bool.true Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1965 n I A ec_h2 C ec97860_2686_1_1825 ec97860_2686_1_1931 Bool.true Bool.false (ec97860_2686_1_2411 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2417 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1724 ec97860_2686_1_1676) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1724 ec97860_2686_1_1676 Bool.false Bool.false (ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1717 Bool.false (nat_lit 25343) (ec97860_2686_1_2074 n I A ec_h0 ec_h2 C ec97860_2686_1_790 (ec97860_2686_1_37 n) ec97860_2686_1_1307 ec97860_2686_1_1157 (ec97860_2686_1_2066 n I A ec_h0 ec_h2 C ec97860_2686_1_826 ec97860_2686_1_790 (ec97860_2686_1_1959 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2134 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2218 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2136 n c H I A ec_h0 ec_h2 C h))) (ec97860_2686_1_2282 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2419 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1745 ec97860_2686_1_1504) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2304 n I A ec_h0 C (ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1429 Bool.false (nat_lit 50943) (ec97860_2686_1_1992 n I A ec_h0 C ec97860_2686_1_783 ec97860_2686_1_85 ec97860_2686_1_1017 ec97860_2686_1_880 (ec97860_2686_1_2195 n I A ec_h0 C) (ec97860_2686_1_1981 n I A ec_h0 C (nat_lit 1) ec97860_2686_1_85 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2414064)) (ec97860_2686_1_2211 n I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2428 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1660 ec97860_2686_1_1714) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2301 n I A ec_h0 ec_h2 C (ec97860_2686_1_2240 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2429 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1080 ec97860_2686_1_1561) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1080 ec97860_2686_1_1561 Bool.true Bool.false (ec97860_2686_1_2073 n I A ec_h0 ec_h2 C ec97860_2686_1_1005 Bool.true (nat_lit 83893) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 (nat_lit 0) ec97860_2686_1_961 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2068 n I A ec_h0 ec_h2 C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1202608)) (ec97860_2686_1_2229 n I A ec_h0 ec_h2 C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec97860_2686_1_2349 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2430 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1723 ec97860_2686_1_1476) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2323 I A ec_h0 ec_h2 C (ec97860_2686_1_2243 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2431 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1563 ec97860_2686_1_1865) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2235 n I A ec_h0 C (ec97860_2686_1_2330 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2432 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_1912 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1878 ec97860_2686_1_1912) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1878 ec97860_2686_1_1912 Bool.false Bool.false (ec97860_2686_1_2428 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2438 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1483 ec97860_2686_1_1760) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2293 n I A ec_h0 ec_h2 C (ec97860_2686_1_2329 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2439 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1711 ec97860_2686_1_1718) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2344 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2316 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2464 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_1958 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1889 ec97860_2686_1_1958) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1889 ec97860_2686_1_1958 Bool.false Bool.false (ec97860_2686_1_2439 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2466 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1651 ec97860_2686_1_1890) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2058 n I A ec_h0 ec_h2 C ec97860_2686_1_1651 ec97860_2686_1_1890 Bool.false Bool.false (ec97860_2686_1_2055 n I A ec_h0 ec_h2 C ec97860_2686_1_1631 Bool.false (nat_lit 3) (ec97860_2686_1_2053 n I A ec_h0 ec_h2 C (ec97860_2686_1_165 I ec_h0) n ec97860_2686_1_1176 ec97860_2686_1_1142 (ec97860_2686_1_2047 n I A ec_h0 ec_h2 C ec97860_2686_1_682 (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_1881 n I A ec_h0 ec_h2) (ec97860_2686_1_2158 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2182 n I A ec_h0 ec_h2 C) (ec97860_2686_1_1089 n c H I A ec_h0 ec_h2 C h))) (ec97860_2686_1_2410 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2467 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1648 ec97860_2686_1_1863) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_1648 ec97860_2686_1_1863 Bool.false Bool.false (ec97860_2686_1_1997 n I A ec_h0 C ec97860_2686_1_1624 Bool.false (nat_lit 50943) (ec97860_2686_1_1992 n I A ec_h0 C ec97860_2686_1_94 ec97860_2686_1_790 ec97860_2686_1_1189 ec97860_2686_1_1097 (ec97860_2686_1_1980 n I A ec_h0 C ec97860_2686_1_737 ec97860_2686_1_94 (ec97860_2686_1_1869 n I ec_h0) (ec97860_2686_1_2141 n I A ec_h0 C)) (ec97860_2686_1_1981 n I A ec_h0 C ec97860_2686_1_431 ec97860_2686_1_790 (ec97860_2686_1_1652 I ec_h0) (ec97860_2686_1_2169 n I A ec_h0 C)) ec97860_2686_1_896)) (ec97860_2686_1_2419 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2469 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) ec97860_2686_1_1913 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1937 ec97860_2686_1_1913) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_1937 ec97860_2686_1_1913 Bool.false Bool.false (ec97860_2686_1_2467 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2470 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1745 ec97860_2686_1_1810) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2292 n I A ec_h2 C (ec97860_2686_1_2385 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2471 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) ec97860_2686_1_2024 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1925 ec97860_2686_1_2024) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1965 n I A ec_h2 C ec97860_2686_1_1925 ec97860_2686_1_2024 Bool.false Bool.true (ec97860_2686_1_2470 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2476 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1727 ec97860_2686_1_1838) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2296 I A ec_h0 ec_h2 C (ec97860_2686_1_2430 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2477 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1574 ec97860_2686_1_1885) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2352 n I A ec_h0 ec_h2 C (ec97860_2686_1_2417 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2478 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1762 ec97860_2686_1_1929) (Bool.or Bool.true Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2382 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2403 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2479 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_2090 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1941 ec97860_2686_1_2090) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1941 ec97860_2686_1_2090 Bool.false Bool.false (ec97860_2686_1_2477 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2487 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1612 ec97860_2686_1_1747) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2359 n I A ec_h0 ec_h2 C (ec97860_2686_1_2429 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2488 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) ec97860_2686_1_2093 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_2043 ec97860_2686_1_2093) (Bool.or Bool.true Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1985 n I A ec_h0 C ec97860_2686_1_2043 ec97860_2686_1_2093 Bool.true Bool.false (ec97860_2686_1_2478 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2491 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_2082 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1887 ec97860_2686_1_2082) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1887 ec97860_2686_1_2082 Bool.true Bool.false (ec97860_2686_1_2487 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2493 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_1825 ec97860_2686_1_1931) (Bool.or Bool.true Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2416 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2392 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2494 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1744 ec97860_2686_1_1867) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2360 n I A ec_h0 ec_h2 C (ec97860_2686_1_2438 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2495 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) ec97860_2686_1_2100 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add ec97860_2686_1_2079 ec97860_2686_1_2100) (Bool.or Bool.true Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1965 n I A ec_h2 C ec97860_2686_1_2079 ec97860_2686_1_2100 Bool.true Bool.true (ec97860_2686_1_2493 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2496 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) ec97860_2686_1_1903 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1956 ec97860_2686_1_1903) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2058 n I A ec_h0 ec_h2 C ec97860_2686_1_1956 ec97860_2686_1_1903 Bool.false Bool.true (ec97860_2686_1_2494 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2499 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1878 ec97860_2686_1_1912) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2432 n I A ec_h0 ec_h2 C (ec97860_2686_1_2412 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2500 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_1937 ec97860_2686_1_1913) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2469 n I A ec_h0 C (ec97860_2686_1_2431 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2501 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1887 ec97860_2686_1_2082) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2491 n I A ec_h0 ec_h2 C (ec97860_2686_1_2499 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2502 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) ec97860_2686_1_2110 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_2101 ec97860_2686_1_2110) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_2101 ec97860_2686_1_2110 Bool.true Bool.false (ec97860_2686_1_2501 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2503 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1977 n I A ec_h0 C) (Nat.add ec97860_2686_1_2043 ec97860_2686_1_2093) (Bool.or Bool.true Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2488 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2500 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2519 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_1046 I ec_h0) (ec97860_2686_1_897 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2251 n I A ec_h0 C (ec97860_2686_1_2503 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2520 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec97860_2686_1_842 I A C) (ec97860_2686_1_251 I ec_h0) → False :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec97860_2686_1_842 I A C) (ec97860_2686_1_251 I ec_h0)) (ec97860_2686_1_897 I A C) (ec97860_2686_1_1046 I ec_h0) (ec97860_2686_1_993 I A C (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_2139 n c H I A ec_h0 ec_h2 C h)) (ec97860_2686_1_2519 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2521 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_251 I ec_h0) (ec97860_2686_1_842 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec97860_2686_1_842 I A C) (ec97860_2686_1_251 I ec_h0) (ec97860_2686_1_2520 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2522 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1137 ec97860_2686_1_1160) Bool.true :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2032 I A ec_h0 ec_h2 C (ec97860_2686_1_251 I ec_h0) (ec97860_2686_1_842 I A C) ec97860_2686_1_1137 ec97860_2686_1_1160 (ec97860_2686_1_2035 I A ec_h0 ec_h2 C (ec97860_2686_1_165 I ec_h0) ec97860_2686_1_1087 (nat_lit 4) (ec97860_2686_1_2031 I A ec_h0 ec_h2 C ec97860_2686_1_590 (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_1862 I A ec_h0 ec_h2) (ec97860_2686_1_2155 I A ec_h0 ec_h2 C))) (ec97860_2686_1_2146 I A ec_h0 ec_h2 C) (ec97860_2686_1_2521 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2539 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_850 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2540 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_118 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1496 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2541 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) ec97860_2686_1_68 (ec97860_2686_1_850 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1876 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2542 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_118 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1499 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2544 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1490 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2545 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2070 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2073 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2546 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_2686_1_204 I A C) ec97860_2686_1_145) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2139 n c H I A ec_h0 ec_h2 C h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2547 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec97860_2686_1_842 I A C) (ec97860_2686_1_791 I A ec_h0 ec_h2) → False :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec97860_2686_1_842 I A C) (ec97860_2686_1_791 I A ec_h0 ec_h2)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_2101 ec97860_2686_1_2110) (ec97860_2686_1_2502 n I A ec_h0 ec_h2 C (ec97860_2686_1_2479 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2464 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2076 n I A ec_h0 ec_h2 C ec97860_2686_1_1824 ec97860_2686_1_1805 Bool.false Bool.false (ec97860_2686_1_2545 n I A ec_h0 ec_h2 C ec97860_2686_1_1822 Bool.false (nat_lit 127) (ec97860_2686_1_2239 n I A ec_h0 ec_h2 C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec97860_2686_1_157 A ec_h2) (ec97860_2686_1_165 I ec_h0)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec97860_2686_1_118 (ec97860_2686_1_1325 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_495 ec97860_2686_1_747) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_2686_1_2538 I A ec_h0 ec_h2) (nat_lit 0) (ec97860_2686_1_156 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec97860_2686_1_2543 I A ec_h0 ec_h2 C)) (ec97860_2686_1_2540 I A ec_h0 ec_h2 C (nat_lit 1) (ec97860_2686_1_2538 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec97860_2686_1_2541 I A ec_h0 ec_h2 C)) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_2543 I A ec_h0 ec_h2 C) ec97860_2686_1_495 ec97860_2686_1_747 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_2543 I A ec_h0 ec_h2 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_2686_1_2537 I A C) (nat_lit 0) ec97860_2686_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_2686_1_2543 I A ec_h0 ec_h2 C)) (ec97860_2686_1_2542 I A ec_h0 ec_h2 C ec97860_2686_1_68 (ec97860_2686_1_2537 I A C) (ec97860_2686_1_2539 I A ec_h0 ec_h2) (ec97860_2686_1_2544 I A ec_h0 ec_h2 C)) (ec97860_2686_1_2546 n c H I A ec_h0 ec_h2 C h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_2543 I A ec_h0 ec_h2 C) (ec97860_2686_1_2537 I A C) (ec97860_2686_1_791 I A ec_h0 ec_h2) ec97860_2686_1_338 ec97860_2686_1_394 (ec97860_2686_1_2540 I A ec_h0 ec_h2 C ec97860_2686_1_68 (ec97860_2686_1_2537 I A C) (ec97860_2686_1_2539 I A ec_h0 ec_h2) (ec97860_2686_1_2544 I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_2543 I A ec_h0 ec_h2 C) (ec97860_2686_1_2538 I A ec_h0 ec_h2) ec97860_2686_1_197 (nat_lit 4) (ec97860_2686_1_2542 I A ec_h0 ec_h2 C (nat_lit 1) (ec97860_2686_1_2538 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec97860_2686_1_2541 I A ec_h0 ec_h2 C))) h_1)))))) (ec97860_2686_1_2545 n I A ec_h0 ec_h2 C ec97860_2686_1_1803 Bool.false (nat_lit 127) (ec97860_2686_1_2371 n I A ec_h0 ec_h2 C (ec97860_2686_1_993 I A C (ec97860_2686_1_2538 I A ec_h0 ec_h2) (ec97860_2686_1_2546 n c H I A ec_h0 ec_h2 C h) h_1))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2548 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → (@LT.lt.{0} Real Real.instLT (ec97860_2686_1_791 I A ec_h0 ec_h2) (ec97860_2686_1_842 I A C) → False) → False :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec97860_2686_1_842 I A C) (ec97860_2686_1_791 I A ec_h0 ec_h2) (ec97860_2686_1_2547 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2556 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_403) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1807 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2579 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885688) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885688) ec97860_2686_1_4) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1310 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2585 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) ec97860_2686_1_70) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1319 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2594 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42692) ec97860_2686_1_133) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1725 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2605 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec97860_2686_1_50) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1327 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2617 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 169885708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 169885708) ec97860_2686_1_131) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1547 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2619 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1197 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2626 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_717) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1908 n I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2627 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836 d) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1962 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2628 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)) (ec97860_2686_1_842 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_784 ec97860_2686_1_718) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2146 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2630 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1965 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2631 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_836 d) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1960 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2632 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2038 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2635 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1967 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2636 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2032 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2637 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1969 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2638 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2036 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2639 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2035 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2640 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_784 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2031 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2641 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2058 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2642 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_794 (ec97860_2686_1_1954 n I A ec_h0 ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2133 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2643 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2055 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2644 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_833 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2047 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2645 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_833 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2046 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2646 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add k l) Bool.true :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2057 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2647 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_595 (ec97860_2686_1_1861 I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2181 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2648 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_2686_1_204 I A C) ec97860_2686_1_145) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2139 n c H I A ec_h0 ec_h2 C h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2649 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_842 I A C)) → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_2552 I A C) (ec97860_2686_1_2560 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_842 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec97860_2686_1_2560 I A ec_h0 ec_h2) (ec97860_2686_1_2552 I A C) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2660 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_403) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2556 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2662 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2632 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2663 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2630 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2664 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836 d) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2627 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2665 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_836 d) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2631 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2666 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2638 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2667 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2635 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2668 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2639 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2669 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_784 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2640 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2670 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2636 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2671 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)) (ec97860_2686_1_842 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_784 ec97860_2686_1_718) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2628 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2672 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2637 n I A ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2673 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_717) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2626 n I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2674 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2641 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2675 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_842 I A C)) → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_2552 I A C) (ec97860_2686_1_2560 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_842 I A C))) ↦ ec97860_2686_1_2649 I A ec_h0 ec_h2 C h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2676 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_833 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2645 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2677 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add k l) Bool.true :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2646 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2678 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_595 (ec97860_2686_1_1861 I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2647 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2679 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_794 (ec97860_2686_1_1954 n I A ec_h0 ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2642 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2680 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2643 n I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2681 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_833 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2644 n I A ec_h0 ec_h2 C

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


