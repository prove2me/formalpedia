-- Prove2me | Definitions.hex_50.hex_88.Def_OAIQ844VE334
-- name    : OAIQ844VE334
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:35:47.185161+00:00
-- url     : https://prove2.me/theorems/508869e2-8293-5503-8d81-1c3e7a03e8df
-- title:
--   Definitions bundle OAIQ844VE334 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 179 declarations of OpenAI's Lean: 111 definitions and 68 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1370`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1423`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1464`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1518`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1561`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3560`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3567`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3570`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3580`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3581`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3586`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3589`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3631`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3636`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3637`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3638`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3639`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3640`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3641`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3642`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3643`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3644`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3682`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3685`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3686`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3687`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3688`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3689`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3690`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3691`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3692`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3725`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3733`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3734`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3744`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3753`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3768`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3776`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3781`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_3785` and 71 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE314`, `OAIQ844VE315`, `OAIQ844VE316` and `OAIQ844VE318` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE346`, `OAIQ844VE347`, `OAIQ844VE348`, `OAIQ844VE351` and `OAIQ844VE352`.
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
import Definitions.hex_dd.hex_f5.Def_OAIQ844VE314
import Definitions.hex_a1.hex_27.Def_OAIQ844VE315
import Definitions.hex_cc.hex_67.Def_OAIQ844VE316
import Definitions.hex_ad.hex_49.Def_OAIQ844VE318

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec97860_2686_1_1916 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2789474368) ec97860_2686_1_226 (ec97860_2686_1_1598 I A C) ec97860_2686_1_100 (ec97860_2686_1_1179 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1667 I A C ec97860_2686_1_100 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1179 I A C) (ec97860_2686_1_1663 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1936 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C) ec97860_2686_1_154 (ec97860_2686_1_1210 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1688 I A C ec97860_2686_1_154 ec97860_2686_1_901 (ec97860_2686_1_1210 I A C) (ec97860_2686_1_1686 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1976 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_817 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1978 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_817 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1982 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1984 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) d t :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1988 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add k l) Bool.true :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1975 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1989 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1975 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1990 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1975 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1991 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1975 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1995 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_2686_1_1975 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1996 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1975 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2002 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1237) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364 ec97860_2686_1_51) :=
  ec97860_2686_1_1329 ec97860_2686_1_51 ec97860_2686_1_160 ec97860_2686_1_344 ec97860_2686_1_1923

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2003 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1238) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364 ec97860_2686_1_51) :=
  ec97860_2686_1_1355 ec97860_2686_1_51 ec97860_2686_1_160 ec97860_2686_1_336 ec97860_2686_1_1924

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2040 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885688) ec97860_2686_1_194 (ec97860_2686_1_1550 I A ec_h0 ec_h2)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_194 ec97860_2686_1_4) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1614 I A ec_h0 ec_h2 ec97860_2686_1_4 ec97860_2686_1_160 (ec97860_2686_1_1193 I A ec_h0 ec_h2) (ec97860_2686_1_1905 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2045 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2789474368) ec97860_2686_1_226 (ec97860_2686_1_1598 I A C) ec97860_2686_1_13 ec97860_2686_1_524 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1667 I A C ec97860_2686_1_13 (ec97860_2686_1_842 I A C) ec97860_2686_1_524 (ec97860_2686_1_1916 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2059 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C) ec97860_2686_1_67 ec97860_2686_1_518 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1688 I A C ec97860_2686_1_67 (ec97860_2686_1_897 I A C) ec97860_2686_1_518 (ec97860_2686_1_1936 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2060 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_321 (nat_lit 1)) :=
  ec97860_2686_1_1360 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec97860_2686_1_2010

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2086 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @Eq.{1} Nat (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C) (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n)) → @LE.le.{0} Real Real.instLE (ec97860_2686_1_1183 c I A C) (ec97860_2686_1_726 n c) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (hc : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) c) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) (hm : @Eq.{1} Nat (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C) (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) n))) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec97860_2686_1_1183 c I A C) (ec97860_2686_1_726 n c)) (@LE.le.{0} Real Real.instLE (ec97860_2686_1_260 (ec97860_2686_1_1240 n c)) (ec97860_2686_1_726 n c)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec97860_2686_1_1183 c I A C) (ec97860_2686_1_726 n c)) (@LE.le.{0} Real Real.instLE (ec97860_2686_1_260 (ec97860_2686_1_1240 n c)) (ec97860_2686_1_726 n c))) (ec97860_2686_1_858 n I A C (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec97860_2686_1_260 (ec97860_2686_1_180 (ec97860_2686_1_558 (ec97860_2686_1_30 _a) ec97860_2686_1_145) c)) (ec97860_2686_1_726 n c)) hm)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.room n c (ec97860_2686_1_1096 n c H I A ec_h0 ec_h2 C h) (@ec97860_2686_1_2 ec97860_2686_1_174 ec97860_2686_1_160 c (@zero_le_one.{0} Real Real.instZero Real.instOne ec97860_2686_1_34 Real.instZeroLEOneClass) hc) ec97860_2686_1_152 (@le_rfl.{0} Nat Nat.instPreorder ec97860_2686_1_152))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2089 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2789474368) ec97860_2686_1_226 (ec97860_2686_1_1598 I A C)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_226 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1664 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2789474368)) (ec97860_2686_1_2045 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2091 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5456384) ec97860_2686_1_219 (ec97860_2686_1_1617 I A C)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_219 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1684 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5456384)) (ec97860_2686_1_2059 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2106 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2)) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_223 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1792 I A ec_h0 ec_h2 (nat_lit 1) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec97860_2686_1_2097 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2112 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_325 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1774 I A ec_h0 ec_h2 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46660)) (ec97860_2686_1_2103 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2115 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_354 ec97860_2686_1_70) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1811 I A ec_h0 ec_h2 ec97860_2686_1_70 ec97860_2686_1_160 (ec97860_2686_1_1186 I A ec_h0 ec_h2) (ec97860_2686_1_2102 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2124 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_793 (ec97860_2686_1_1928 n I A C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_793 (ec97860_2686_1_263 I ec_h0) (ec97860_2686_1_1928 n I A C) (ec97860_2686_1_1982 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2131 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_387 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1833 I A ec_h0 ec_h2 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42692)) (ec97860_2686_1_2125 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2142 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_756 (ec97860_2686_1_1895 n I A C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_756 ec97860_2686_1_790 (ec97860_2686_1_1895 n I A C) (ec97860_2686_1_2124 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2152 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_723 (ec97860_2686_1_1874 n I A C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_723 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1874 n I A C) (ec97860_2686_1_2142 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2161 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_692 (ec97860_2686_1_1804 n) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_692 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1804 n) (ec97860_2686_1_2152 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2167 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)) (ec97860_2686_1_37 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_817 ec97860_2686_1_596) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1976 n I A ec_h0 C ec97860_2686_1_596 (ec97860_2686_1_37 n) (ec97860_2686_1_1763 n) (ec97860_2686_1_2161 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2168 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_596 (ec97860_2686_1_1763 n) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_596 (ec97860_2686_1_37 n) (ec97860_2686_1_1763 n) (ec97860_2686_1_2161 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2175 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_529 ec97860_2686_1_1611 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_529 (ec97860_2686_1_766 n) ec97860_2686_1_1611 (ec97860_2686_1_2168 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2183 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_397 ec97860_2686_1_1239 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_397 ec97860_2686_1_783 ec97860_2686_1_1239 (ec97860_2686_1_2175 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2184 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_783) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_817 ec97860_2686_1_397) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1978 n I A ec_h0 C ec97860_2686_1_397 ec97860_2686_1_783 ec97860_2686_1_1239 (ec97860_2686_1_2175 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2192 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_184 ec97860_2686_1_1034 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_184 ec97860_2686_1_83 ec97860_2686_1_1034 (ec97860_2686_1_2183 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2200 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_117 ec97860_2686_1_771 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_117 ec97860_2686_1_85 ec97860_2686_1_771 (ec97860_2686_1_2192 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2210 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_79 ec97860_2686_1_345 :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1984 n I A ec_h0 C ec97860_2686_1_79 ec97860_2686_1_160 ec97860_2686_1_345 (ec97860_2686_1_2200 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1529 (Nat.add ec97860_2686_1_887 ec97860_2686_1_954) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1529 ec97860_2686_1_887 ec97860_2686_1_954 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1529 ec97860_2686_1_162 ec97860_2686_1_277 ec97860_2686_1_568 ec97860_2686_1_439 (ec97860_2686_1_1531 ec97860_2686_1_87 ec97860_2686_1_539 (nat_lit 128) (ec97860_2686_1_1524 ec97860_2686_1_8 ec97860_2686_1_87 ec97860_2686_1_472 ec97860_2686_1_1883)) (ec97860_2686_1_1533 ec97860_2686_1_160 ec97860_2686_1_334 (nat_lit 4255) (ec97860_2686_1_1527 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec97860_2686_1_1948)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 23164) ec97860_2686_1_321 ec97860_2686_1_1234 (Nat.add ec97860_2686_1_999 ec97860_2686_1_1700) ec97860_2686_1_162 ec97860_2686_1_277 (Nat.mul (nat_lit 128) ec97860_2686_1_586) (Nat.mul (nat_lit 4255) ec97860_2686_1_485) (ec97860_2686_1_1389 ec97860_2686_1_87 ec97860_2686_1_586 (nat_lit 128) (ec97860_2686_1_1360 ec97860_2686_1_46 ec97860_2686_1_87 ec97860_2686_1_458 ec97860_2686_1_1922)) (ec97860_2686_1_1392 ec97860_2686_1_160 ec97860_2686_1_485 (nat_lit 4255) (ec97860_2686_1_1345 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23164)) ec97860_2686_1_2010)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec97860_2686_1_1388 ec97860_2686_1_999 ec97860_2686_1_1700 Bool.false Bool.false (ec97860_2686_1_1379 ec97860_2686_1_933 Bool.false (nat_lit 1279) (ec97860_2686_1_1403 ec97860_2686_1_85 ec97860_2686_1_160 ec97860_2686_1_703 ec97860_2686_1_427 (ec97860_2686_1_1345 ec97860_2686_1_119 ec97860_2686_1_85 ec97860_2686_1_768 ec97860_2686_1_1835) ec97860_2686_1_2060 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec97860_2686_1_85 ec97860_2686_1_783 ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec97860_2686_1_85 ec97860_2686_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)) ec97860_2686_1_1491))) (ec97860_2686_1_1388 ec97860_2686_1_1072 ec97860_2686_1_1313 Bool.false Bool.false (ec97860_2686_1_1403 ec97860_2686_1_170 ec97860_2686_1_276 ec97860_2686_1_753 ec97860_2686_1_618 (ec97860_2686_1_1392 ec97860_2686_1_96 ec97860_2686_1_725 (nat_lit 128) (ec97860_2686_1_1345 ec97860_2686_1_200 ec97860_2686_1_96 ec97860_2686_1_1028 ec97860_2686_1_1333)) (ec97860_2686_1_1389 ec97860_2686_1_160 ec97860_2686_1_427 (nat_lit 2975) ec97860_2686_1_2060) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 35064) ec97860_2686_1_216 ec97860_2686_1_1016 (Nat.add ec97860_2686_1_947 ec97860_2686_1_990) ec97860_2686_1_170 ec97860_2686_1_276 (Nat.mul (nat_lit 128) ec97860_2686_1_604) (Nat.mul (nat_lit 2975) ec97860_2686_1_385) (ec97860_2686_1_1207 ec97860_2686_1_96 ec97860_2686_1_604 (nat_lit 128) (ec97860_2686_1_1185 ec97860_2686_1_97 ec97860_2686_1_96 ec97860_2686_1_773 ec97860_2686_1_1182)) (ec97860_2686_1_1196 ec97860_2686_1_160 ec97860_2686_1_385 (nat_lit 2975) (ec97860_2686_1_1181 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec97860_2686_1_1866)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1180 ec97860_2686_1_947 ec97860_2686_1_990 Bool.false Bool.false (ec97860_2686_1_1202 ec97860_2686_1_875 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1180 ec97860_2686_1_169 ec97860_2686_1_299 ec97860_2686_1_572 ec97860_2686_1_477 (ec97860_2686_1_1196 ec97860_2686_1_83 ec97860_2686_1_441 (nat_lit 256) (ec97860_2686_1_1181 ec97860_2686_1_36 ec97860_2686_1_83 ec97860_2686_1_540 ec97860_2686_1_1765)) (ec97860_2686_1_1207 ec97860_2686_1_160 ec97860_2686_1_358 (nat_lit 595) (ec97860_2686_1_1185 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35064)) ec97860_2686_1_1866)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5784) ec97860_2686_1_227 ec97860_2686_1_1281 (Nat.add ec97860_2686_1_892 ec97860_2686_1_967) ec97860_2686_1_169 ec97860_2686_1_299 (Nat.mul (nat_lit 256) ec97860_2686_1_532) (Nat.mul (nat_lit 595) ec97860_2686_1_404) (ec97860_2686_1_1463 ec97860_2686_1_83 ec97860_2686_1_532 (nat_lit 256) (ec97860_2686_1_1425 ec97860_2686_1_65 ec97860_2686_1_83 ec97860_2686_1_513 ec97860_2686_1_1859)) (ec97860_2686_1_1472 ec97860_2686_1_160 ec97860_2686_1_404 (nat_lit 595) (ec97860_2686_1_1428 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec97860_2686_1_1918)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1433 ec97860_2686_1_892 ec97860_2686_1_967 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1433 ec97860_2686_1_827 Bool.false (nat_lit 594) (ec97860_2686_1_1468 ec97860_2686_1_783 ec97860_2686_1_160 ec97860_2686_1_597 ec97860_2686_1_355 (ec97860_2686_1_1428 ec97860_2686_1_114 ec97860_2686_1_783 ec97860_2686_1_777 ec97860_2686_1_1426) (ec97860_2686_1_1425 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5784)) ec97860_2686_1_1918) ec97860_2686_1_1491)) (ec97860_2686_1_1468 ec97860_2686_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec97860_2686_1_783) ec97860_2686_1_633 ec97860_2686_1_687 (ec97860_2686_1_1472 ec97860_2686_1_83 ec97860_2686_1_503 (nat_lit 256) (ec97860_2686_1_1428 ec97860_2686_1_65 ec97860_2686_1_83 ec97860_2686_1_513 ec97860_2686_1_1859)) (ec97860_2686_1_1463 ec97860_2686_1_783 ec97860_2686_1_622 (nat_lit 595) (ec97860_2686_1_1425 ec97860_2686_1_114 ec97860_2686_1_783 ec97860_2686_1_777 ec97860_2686_1_1426)) ec97860_2686_1_554.2))))) (ec97860_2686_1_1202 ec97860_2686_1_902 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec97860_2686_1_1180 ec97860_2686_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec97860_2686_1_83) ec97860_2686_1_614 ec97860_2686_1_616 (ec97860_2686_1_1181 ec97860_2686_1_97 ec97860_2686_1_96 ec97860_2686_1_773 ec97860_2686_1_1182) (ec97860_2686_1_1207 ec97860_2686_1_83 ec97860_2686_1_497 (nat_lit 10) (ec97860_2686_1_1185 ec97860_2686_1_36 ec97860_2686_1_83 ec97860_2686_1_540 ec97860_2686_1_1765)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))))))) (ec97860_2686_1_1379 ec97860_2686_1_1291 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec97860_2686_1_1365 ec97860_2686_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec97860_2686_1_161 ec97860_2686_1_96) ec97860_2686_1_585 ec97860_2686_1_1104 (ec97860_2686_1_1345 ec97860_2686_1_46 ec97860_2686_1_87 ec97860_2686_1_458 ec97860_2686_1_1922) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec97860_2686_1_1365 ec97860_2686_1_161 ec97860_2686_1_96 ec97860_2686_1_733 ec97860_2686_1_716 (ec97860_2686_1_1389 ec97860_2686_1_85 ec97860_2686_1_658 (nat_lit 10) (ec97860_2686_1_1360 ec97860_2686_1_119 ec97860_2686_1_85 ec97860_2686_1_768 ec97860_2686_1_1835)) (ec97860_2686_1_1360 ec97860_2686_1_200 ec97860_2686_1_96 ec97860_2686_1_1028 ec97860_2686_1_1333)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1529 ec97860_2686_1_873 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec97860_2686_1_1529 ec97860_2686_1_901 ec97860_2686_1_87 ec97860_2686_1_578 ec97860_2686_1_457 (ec97860_2686_1_1524 ec97860_2686_1_144 ec97860_2686_1_901 ec97860_2686_1_775 ec97860_2686_1_1530) (ec97860_2686_1_1527 ec97860_2686_1_8 ec97860_2686_1_87 ec97860_2686_1_472 ec97860_2686_1_1883) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec97860_2686_1_876 Bool.false (nat_lit 10000000000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec97860_2686_1_258 ec97860_2686_1_139 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2247 :
    @LE.le.{0} Real Real.instLE ec97860_2686_1_978 ec97860_2686_1_277 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 18044) ec97860_2686_1_201 ec97860_2686_1_1328 (Nat.add ec97860_2686_1_887 ec97860_2686_1_954) ec97860_2686_1_978 ec97860_2686_1_277 (Nat.mul (nat_lit 128) ec97860_2686_1_582) (Nat.mul (nat_lit 4255) ec97860_2686_1_324) (ec97860_2686_1_1533 ec97860_2686_1_901 ec97860_2686_1_582 (nat_lit 128) (ec97860_2686_1_1527 ec97860_2686_1_144 ec97860_2686_1_901 ec97860_2686_1_775 ec97860_2686_1_1530)) (ec97860_2686_1_1531 ec97860_2686_1_160 ec97860_2686_1_324 (nat_lit 4255) (ec97860_2686_1_1524 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18044)) ec97860_2686_1_1948)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false ec97860_2686_1_2230

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2277 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.add ec97860_2686_1_693 ec97860_2686_1_437) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1698 I A C ec97860_2686_1_978 ec97860_2686_1_277 ec97860_2686_1_693 ec97860_2686_1_437 (ec97860_2686_1_1695 I A C ec97860_2686_1_901 ec97860_2686_1_598 (nat_lit 128) (ec97860_2686_1_1681 I A C ec97860_2686_1_154 ec97860_2686_1_901 (ec97860_2686_1_1210 I A C) (ec97860_2686_1_1686 I A C))) (ec97860_2686_1_1696 I A C ec97860_2686_1_160 ec97860_2686_1_351 (nat_lit 4255) (ec97860_2686_1_2091 I A C)) ec97860_2686_1_2247

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2278 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.mul (Nat.succ (nat_lit 15)) ec97860_2686_1_907) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1699 I A C ec97860_2686_1_907 Bool.false (nat_lit 15) (ec97860_2686_1_2277 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2285 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) ec97860_2686_1_949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.add ec97860_2686_1_1002 ec97860_2686_1_949) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1692 I A C ec97860_2686_1_1002 ec97860_2686_1_949 Bool.false Bool.false (ec97860_2686_1_2278 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2299 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add ec97860_2686_1_1691 ec97860_2686_1_1593) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1996 n I A ec_h0 C ec97860_2686_1_1691 ec97860_2686_1_1593 Bool.false Bool.false (ec97860_2686_1_1989 n I A ec_h0 C ec97860_2686_1_1671 Bool.false (nat_lit 255) (ec97860_2686_1_1995 n I A ec_h0 C (ec97860_2686_1_454 I A C) (ec97860_2686_1_897 I A C) ec97860_2686_1_1233 ec97860_2686_1_1158 (ec97860_2686_1_1991 n I A ec_h0 C (ec97860_2686_1_396 I A C) ec97860_2686_1_1209 (nat_lit 20) (ec97860_2686_1_1978 n I A ec_h0 C ec97860_2686_1_723 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1874 n I A C) (ec97860_2686_1_2142 n I A ec_h0 C))) (ec97860_2686_1_1976 n I A ec_h0 C ec97860_2686_1_692 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1804 n) (ec97860_2686_1_2152 n I A ec_h0 C)) (ec97860_2686_1_746 I A C))) (ec97860_2686_1_1989 n I A ec_h0 C ec97860_2686_1_1566 Bool.false (nat_lit 50943) (ec97860_2686_1_1995 n I A ec_h0 C ec97860_2686_1_94 ec97860_2686_1_790 ec97860_2686_1_866 ec97860_2686_1_1232 (ec97860_2686_1_1978 n I A ec_h0 C (nat_lit 1) ec97860_2686_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2416112)) (ec97860_2686_1_2210 n I A ec_h0 C)) (ec97860_2686_1_1976 n I A ec_h0 C ec97860_2686_1_756 ec97860_2686_1_790 (ec97860_2686_1_1895 n I A C) (ec97860_2686_1_2124 n I A ec_h0 C)) ec97860_2686_1_896))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2337 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec97860_2686_1_94 ec97860_2686_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add ec97860_2686_1_1528 ec97860_2686_1_871) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1995 n I A ec_h0 C ec97860_2686_1_511 ec97860_2686_1_94 ec97860_2686_1_1528 ec97860_2686_1_871 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec97860_2686_1_1975 n I A ec_h0 C) ec97860_2686_1_178 ec97860_2686_1_83 ec97860_2686_1_1033 ec97860_2686_1_1035 (ec97860_2686_1_1991 n I A ec_h0 C ec97860_2686_1_85 ec97860_2686_1_968 (nat_lit 1) (ec97860_2686_1_1978 n I A ec_h0 C ec97860_2686_1_117 ec97860_2686_1_85 ec97860_2686_1_771 (ec97860_2686_1_2192 n I A ec_h0 C))) (ec97860_2686_1_1978 n I A ec_h0 C ec97860_2686_1_184 ec97860_2686_1_83 ec97860_2686_1_1034 (ec97860_2686_1_2183 n I A ec_h0 C))) (ec97860_2686_1_1976 n I A ec_h0 C (nat_lit 1) ec97860_2686_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2416112)) (ec97860_2686_1_2210 n I A ec_h0 C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2338 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add ec97860_2686_1_1528 ec97860_2686_1_871) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2337 n I A ec_h0 C ec97860_2686_1_559

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2347 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.mul (Nat.succ (nat_lit 50943)) ec97860_2686_1_1708) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1989 n I A ec_h0 C ec97860_2686_1_1708 Bool.false (nat_lit 50943) (ec97860_2686_1_2338 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2353 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add ec97860_2686_1_1041 ec97860_2686_1_1532) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1996 n I A ec_h0 C ec97860_2686_1_1041 ec97860_2686_1_1532 Bool.true Bool.false (ec97860_2686_1_1989 n I A ec_h0 C ec97860_2686_1_977 Bool.true (nat_lit 169149) (ec97860_2686_1_1988 n I A ec_h0 C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 (nat_lit 0) ec97860_2686_1_935 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_2686_1_1975 n I A ec_h0 C)) (ec97860_2686_1_1976 n I A ec_h0 C ec97860_2686_1_79 ec97860_2686_1_160 ec97860_2686_1_345 (ec97860_2686_1_2200 n I A ec_h0 C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec97860_2686_1_1989 n I A ec_h0 C ec97860_2686_1_1505 Bool.false (nat_lit 169149) (ec97860_2686_1_1995 n I A ec_h0 C ec97860_2686_1_160 ec97860_2686_1_783 ec97860_2686_1_904 ec97860_2686_1_1055 (ec97860_2686_1_1978 n I A ec_h0 C ec97860_2686_1_79 ec97860_2686_1_160 ec97860_2686_1_345 (ec97860_2686_1_2200 n I A ec_h0 C)) (ec97860_2686_1_1976 n I A ec_h0 C ec97860_2686_1_397 ec97860_2686_1_783 ec97860_2686_1_1239 (ec97860_2686_1_2175 n I A ec_h0 C)) ec97860_2686_1_1040))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2358 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) ec97860_2686_1_1818 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add ec97860_2686_1_1720 ec97860_2686_1_1818) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1996 n I A ec_h0 C ec97860_2686_1_1720 ec97860_2686_1_1818 Bool.false Bool.false (ec97860_2686_1_2347 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2384 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add ec97860_2686_1_1541 ec97860_2686_1_1591) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1996 n I A ec_h0 C ec97860_2686_1_1541 ec97860_2686_1_1591 Bool.false Bool.false (ec97860_2686_1_1989 n I A ec_h0 C ec97860_2686_1_1525 Bool.false (nat_lit 50943) (ec97860_2686_1_1995 n I A ec_h0 C ec97860_2686_1_783 ec97860_2686_1_85 ec97860_2686_1_1069 ec97860_2686_1_980 (ec97860_2686_1_2184 n I A ec_h0 C) (ec97860_2686_1_1976 n I A ec_h0 C ec97860_2686_1_117 ec97860_2686_1_85 ec97860_2686_1_771 (ec97860_2686_1_2192 n I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec97860_2686_1_1989 n I A ec_h0 C ec97860_2686_1_1571 Bool.false (nat_lit 198) (ec97860_2686_1_1990 n I A ec_h0 C ec97860_2686_1_816 ec97860_2686_1_169 ec97860_2686_1_1083 ec97860_2686_1_1054 (ec97860_2686_1_1991 n I A ec_h0 C ec97860_2686_1_783 ec97860_2686_1_1069 (nat_lit 594) (ec97860_2686_1_2184 n I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1975 n I A ec_h0 C) ec97860_2686_1_83 ec97860_2686_1_1012 (nat_lit 256) (ec97860_2686_1_1976 n I A ec_h0 C ec97860_2686_1_184 ec97860_2686_1_83 ec97860_2686_1_1034 (ec97860_2686_1_2183 n I A ec_h0 C))) ec97860_2686_1_563))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2406 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add ec97860_2686_1_1635 ec97860_2686_1_1854) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1996 n I A ec_h0 C ec97860_2686_1_1635 ec97860_2686_1_1854 Bool.false Bool.false (ec97860_2686_1_1989 n I A ec_h0 C ec97860_2686_1_1602 Bool.false (nat_lit 5119) (ec97860_2686_1_1995 n I A ec_h0 C (ec97860_2686_1_98 n) (ec97860_2686_1_766 n) ec97860_2686_1_1170 ec97860_2686_1_1085 (ec97860_2686_1_1991 n I A ec_h0 C (ec97860_2686_1_37 n) ec97860_2686_1_1136 (nat_lit 10) (ec97860_2686_1_1978 n I A ec_h0 C ec97860_2686_1_596 (ec97860_2686_1_37 n) (ec97860_2686_1_1763 n) (ec97860_2686_1_2161 n I A ec_h0 C))) (ec97860_2686_1_1976 n I A ec_h0 C ec97860_2686_1_529 (ec97860_2686_1_766 n) ec97860_2686_1_1611 (ec97860_2686_1_2168 n I A ec_h0 C)) (ec97860_2686_1_564 n))) (ec97860_2686_1_2299 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2472 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add ec97860_2686_1_1720 ec97860_2686_1_1818) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2358 n I A ec_h0 C (ec97860_2686_1_2384 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2473 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) ec97860_2686_1_1946 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add ec97860_2686_1_1911 ec97860_2686_1_1946) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1996 n I A ec_h0 C ec97860_2686_1_1911 ec97860_2686_1_1946 Bool.false Bool.true (ec97860_2686_1_2472 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2480 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1699 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2482 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1685 I A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1685 I A C) (Nat.add k l) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1690 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2509 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1982 n I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2510 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1989 n I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2511 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_817 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1976 n I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2512 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1996 n I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2513 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_817 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1978 n I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2514 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1975 n I A ec_h0 C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1975 n I A ec_h0 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1990 n I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2515 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)) (ec97860_2686_1_37 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_817 ec97860_2686_1_596) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2167 n I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2516 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_842 I A C)) → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_842 I A C) (ec97860_2686_1_2504 I ec_h0) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_842 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec97860_2686_1_2504 I ec_h0) (ec97860_2686_1_842 I A C) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2517 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_842 I A C)) → False :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_842 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C) (Nat.add ec97860_2686_1_2084 ec97860_2686_1_2096) (ec97860_2686_1_2512 n I A ec_h0 C ec97860_2686_1_2084 ec97860_2686_1_2096 Bool.true Bool.true (ec97860_2686_1_2512 n I A ec_h0 C ec97860_2686_1_1891 ec97860_2686_1_1926 Bool.true Bool.false (ec97860_2686_1_2512 n I A ec_h0 C ec97860_2686_1_1693 ec97860_2686_1_1730 Bool.false Bool.true (ec97860_2686_1_2510 n I A ec_h0 C ec97860_2686_1_1668 Bool.false (nat_lit 255) (ec97860_2686_1_2514 n I A ec_h0 C (ec97860_2686_1_2505 I ec_h0) (ec97860_2686_1_37 n) ec97860_2686_1_1247 ec97860_2686_1_1132 (ec97860_2686_1_2513 n I A ec_h0 C ec97860_2686_1_793 (ec97860_2686_1_2505 I ec_h0) (ec97860_2686_1_2508 n I A C) (ec97860_2686_1_2509 n I A ec_h0 C)) (ec97860_2686_1_2515 n I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec97860_2686_1_2504 I ec_h0) n (ec97860_2686_1_1089 n c H I A ec_h0 ec_h2 C h) (ec97860_2686_1_893 I A C (ec97860_2686_1_2504 I ec_h0) (ec97860_2686_1_704 I A C) (ec97860_2686_1_2516 I A ec_h0 C h_1))))) (ec97860_2686_1_2353 n I A ec_h0 C)) (ec97860_2686_1_2406 n I A ec_h0 C)) (ec97860_2686_1_2473 n I A ec_h0 C (ec97860_2686_1_2512 n I A ec_h0 C ec97860_2686_1_1678 ec97860_2686_1_1870 Bool.false Bool.true (ec97860_2686_1_2510 n I A ec_h0 C ec97860_2686_1_1655 Bool.false (nat_lit 50943) (ec97860_2686_1_2514 n I A ec_h0 C ec97860_2686_1_790 (ec97860_2686_1_37 n) ec97860_2686_1_1228 ec97860_2686_1_1132 (ec97860_2686_1_2513 n I A ec_h0 C ec97860_2686_1_756 ec97860_2686_1_790 (ec97860_2686_1_1895 n I A C) (ec97860_2686_1_2124 n I A ec_h0 C)) (ec97860_2686_1_2515 n I A ec_h0 C) (ec97860_2686_1_2136 n c H I A ec_h0 ec_h2 C h))) (ec97860_2686_1_2512 n I A ec_h0 C ec97860_2686_1_1649 ec97860_2686_1_1707 Bool.false Bool.true (ec97860_2686_1_2510 n I A ec_h0 C ec97860_2686_1_1625 Bool.false (nat_lit 5119) (ec97860_2686_1_2514 n I A ec_h0 C (ec97860_2686_1_766 n) (ec97860_2686_1_2507 I A C) ec97860_2686_1_1091 ec97860_2686_1_1200 (ec97860_2686_1_2513 n I A ec_h0 C ec97860_2686_1_529 (ec97860_2686_1_766 n) ec97860_2686_1_1611 (ec97860_2686_1_2168 n I A ec_h0 C)) (ec97860_2686_1_2511 n I A ec_h0 C ec97860_2686_1_723 (ec97860_2686_1_2507 I A C) (ec97860_2686_1_1874 n I A C) (ec97860_2686_1_2142 n I A ec_h0 C)) (ec97860_2686_1_2138 n c H I A ec_h0 ec_h2 C h))) (ec97860_2686_1_2510 n I A ec_h0 C ec97860_2686_1_1687 Bool.true (nat_lit 255) (ec97860_2686_1_1988 n I A ec_h0 C (ec97860_2686_1_2506 I A C) (ec97860_2686_1_2505 I ec_h0) ec97860_2686_1_1174 ec97860_2686_1_1248 (ec97860_2686_1_2513 n I A ec_h0 C ec97860_2686_1_692 (ec97860_2686_1_2506 I A C) (ec97860_2686_1_1804 n) (ec97860_2686_1_2152 n I A ec_h0 C)) (ec97860_2686_1_2511 n I A ec_h0 C ec97860_2686_1_793 (ec97860_2686_1_2505 I ec_h0) (ec97860_2686_1_2508 n I A C) (ec97860_2686_1_2509 n I A ec_h0 C)) (ec97860_2686_1_891 I A C (ec97860_2686_1_2504 I ec_h0) (ec97860_2686_1_2516 I A ec_h0 C h_1) (ec97860_2686_1_2139 n c H I A ec_h0 ec_h2 C h)))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2518 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_842 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_842 I A C)) (ec97860_2686_1_2517 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2558 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 169885708) ec97860_2686_1_354 (ec97860_2686_1_1802 I A ec_h0 ec_h2)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_354 ec97860_2686_1_70) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2115 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2559 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1767 I A ec_h0 ec_h2)) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_223 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2106 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2607 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46660) ec97860_2686_1_325 (ec97860_2686_1_1734 I A ec_h0 ec_h2)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_325 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2112 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2618 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42692) ec97860_2686_1_387 (ec97860_2686_1_1820 I A ec_h0 ec_h2)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_387 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2131 I A ec_h0 ec_h2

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
@[reducible] noncomputable def ec27162_8072_1_844 :
    Nat :=
  ec27162_8072_1_557 ec27162_8072_1_93

omit g in
@[reducible] noncomputable def ec27162_8072_1_1370 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1330

omit g in
@[reducible] noncomputable def ec27162_8072_1_1423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1370

omit g in
@[reducible] noncomputable def ec27162_8072_1_1464 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1423

omit g in
@[reducible] noncomputable def ec27162_8072_1_1518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1464

omit g in
@[reducible] noncomputable def ec27162_8072_1_1561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1518

omit g in
@[reducible] noncomputable def ec27162_8072_1_3560 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_1350 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3567 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_1344 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3570 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_5) :=
  fun (H c : Real) ↦ ec27162_8072_1_1358 H c

omit g in
@[reducible] noncomputable def ec27162_8072_1_3580 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_2081 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3581 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1168) :=
  fun (B K : Real) ↦ ec27162_8072_1_2693 B K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3586 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_1899 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3589 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_934 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3631 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_1889 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3636 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_470) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2143 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3637 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1126) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2690 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3638 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_610) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2394 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3639 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1065) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2619 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3640 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_821) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2493 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3641 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1202) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2762 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3642 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1173) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2747 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3643 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_980) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2559 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3644 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1215) :=
  fun (H B K : Real) ↦ ec27162_8072_1_2722 H B K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3682 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_211 (ec27162_8072_1_3646 θ) (ec27162_8072_1_3531 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3685 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_320 (ec27162_8072_1_3645 θ) (ec27162_8072_1_3682 H B θ)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3686 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_519 ec27162_8072_1_1179 (ec27162_8072_1_3685 H B θ)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3687 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_681 H (ec27162_8072_1_3686 H B θ)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3688 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_817 (ec27162_8072_1_3497 H K) (ec27162_8072_1_3687 H B θ)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3689 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_968 ec27162_8072_1_137 (ec27162_8072_1_3688 H B K θ)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3690 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_1089 (ec27162_8072_1_3595 H K) (ec27162_8072_1_3689 H B K θ)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3691 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_1127 (ec27162_8072_1_3604 H K) (ec27162_8072_1_3690 H B K θ)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3692 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1180) :=
  fun (H B K : Real) (θ : Int) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 562949953421314000000003600) ec27162_8072_1_1180 (ec27162_8072_1_3468 H B) (ec27162_8072_1_3691 H B K θ)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3725 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_3548 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3733 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_3498 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3734 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_3631 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3744 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_3560 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3753 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_3567 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3768 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_3472 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3776 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_3586 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3781 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_5) :=
  fun (H c : Real) ↦ ec27162_8072_1_3570 H c

omit g in
@[reducible] noncomputable def ec27162_8072_1_3785 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1168) :=
  fun (B K : Real) ↦ ec27162_8072_1_3581 B K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3803 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_216) :=
  fun (H c : Real) ↦ ec27162_8072_1_3494 H c

omit g in
@[reducible] noncomputable def ec27162_8072_1_3816 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_3492 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3832 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_3531 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3855 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_294) :=
  fun (H c : Real) ↦ ec27162_8072_1_3491 H c

omit g in
@[reducible] noncomputable def ec27162_8072_1_3872 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_3519 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3876 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_3580 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3883 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_980) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3643 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3884 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_3687 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_3885 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_821) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3640 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3886 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1126) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3637 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3887 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1173) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3642 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3888 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_3686 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_3889 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_3685 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_3890 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1202) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3641 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3891 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_3682 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_3892 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_610) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3638 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3893 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_470) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3636 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3894 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1215) :=
  fun (H B K : Real) ↦ ec27162_8072_1_3644 H B K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3895 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1065) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3639 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3904 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3691 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_3911 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3688 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_3916 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3690 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_3917 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3689 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_3974 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_216) :=
  fun (H c : Real) ↦ ec27162_8072_1_3803 H c

omit g in
@[reducible] noncomputable def ec27162_8072_1_4004 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_3776 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4016 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_3816 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4017 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_3832 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4028 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_3768 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4037 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_3876 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4066 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_3753 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4077 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_3744 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4088 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_294) :=
  fun (H c : Real) ↦ ec27162_8072_1_3855 H c

omit g in
@[reducible] noncomputable def ec27162_8072_1_4089 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_3734 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4095 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_3872 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4105 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_3733 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4107 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1168) :=
  fun (B K : Real) ↦ ec27162_8072_1_3785 B K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4113 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_3725 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4116 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_5) :=
  fun (H c : Real) ↦ ec27162_8072_1_3781 H c

omit g in
@[reducible] noncomputable def ec27162_8072_1_4131 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1065) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3895 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4136 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_3884 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4138 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_980) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3883 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4139 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1126) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3886 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4142 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_3889 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4144 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_3891 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4146 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_470) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3893 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4147 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_821) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3885 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4148 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_3888 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4150 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1173) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3887 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4151 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1202) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3890 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4152 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_610) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3892 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_4154 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1215) :=
  fun (H B K : Real) ↦ ec27162_8072_1_3894 H B K

omit g in
@[reducible] noncomputable def ec27162_8072_1_4170 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3916 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4173 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3917 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4185 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3904 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4189 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_3911 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_4194 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_212) :=
  fun (B T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) ec27162_8072_1_212 T (ec27162_8072_1_1616 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4246 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_358) :=
  fun (B T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) ec27162_8072_1_358 (ec27162_8072_1_1343 B) (ec27162_8072_1_4194 B T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4248 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1262) :=
  fun (H c B T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1262 (ec27162_8072_1_4180 H T) (ec27162_8072_1_4151 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4250 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1259) :=
  fun (H B K T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1259 (ec27162_8072_1_4190 H T) (ec27162_8072_1_4154 H B K)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4261 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1288) :=
  fun (H c B T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1288 ec27162_8072_1_131 (ec27162_8072_1_4248 H c B T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4262 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1287) :=
  fun (H B K T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1287 (ec27162_8072_1_4053 H T) (ec27162_8072_1_4250 H B K T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4264 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1333) :=
  fun (H c B T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1333 (ec27162_8072_1_4012 T) (ec27162_8072_1_4261 H c B T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4265 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1362) :=
  fun (H c B T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1362 ec27162_8072_1_141 (ec27162_8072_1_4264 H c B T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4266 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1330) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1330 (ec27162_8072_1_4231 A D κ H c B S) (ec27162_8072_1_4262 H B K T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4267 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1425) :=
  fun (H c B T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1425 (ec27162_8072_1_108 H) (ec27162_8072_1_4265 H c B T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4269 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1481) :=
  fun (H c B T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4255844) ec27162_8072_1_1481 ec27162_8072_1_142 (ec27162_8072_1_4267 H c B T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4287 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1370) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1370 (ec27162_8072_1_4206 A D κ H c S) (ec27162_8072_1_4266 A D κ H c B K S T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4289 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1423) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1423 (ec27162_8072_1_4108 H B) (ec27162_8072_1_4287 A D κ H c B K S T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4292 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1464) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1464 (ec27162_8072_1_4199 A D κ H c S) (ec27162_8072_1_4289 A D κ H c B K S T)

omit g in
@[reducible] noncomputable def ec27162_8072_1_4294 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1518) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 170393600068157400646144396) ec27162_8072_1_1518 (ec27162_8072_1_4063 H c) (ec27162_8072_1_4292 A D κ H c B K S T)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


