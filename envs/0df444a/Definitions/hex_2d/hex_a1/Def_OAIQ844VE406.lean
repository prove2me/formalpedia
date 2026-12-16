-- Prove2me | Definitions.hex_2d.hex_a1.Def_OAIQ844VE406
-- name    : OAIQ844VE406
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:05:22.82873+00:00
-- url     : https://prove2.me/theorems/2da1bd73-838c-5b60-9f01-bda136a93ec2
-- title:
--   Definitions bundle OAIQ844VE406 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 127 declarations of OpenAI's Lean: 1 definition and 126 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_FoldableTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FoldableTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_IdentityCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/IdentityCongruences.lean), [`EffectiveVojta_Obstruction_ProbeCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeCongruences.lean), [`EffectiveVojta_Obstruction_ProbesOfJetAgreement`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbesOfJetAgreement.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean), [`EffectiveVojta_Obstruction_TransportFamilies`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportFamilies.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE269`, `OAIQ844VE395`, `OAIQ844VE396`, `OAIQ844VE397` and `OAIQ844VE398` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE410`, `OAIQ844VE411` and `OAIQ844VE413`.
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.Polynomial.Basic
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
import Definitions.hex_c9.hex_78.Def_OAIQ844VE269
import Definitions.hex_cf.hex_d2.Def_OAIQ844VE395
import Definitions.hex_f0.hex_98.Def_OAIQ844VE396
import Definitions.hex_22.hex_4a.Def_OAIQ844VE397
import Definitions.hex_4b.hex_b6.Def_OAIQ844VE398

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

namespace Setup

variable {P} (C : Setup P)

theorem ec74239_2671_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @Eq.{1} Real (ec74239_2671_1_133 P C) (ec74239_2671_1_122 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_221 ec74239_2671_1_223) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_515 P C (ec74239_2671_1_505 P C)

theorem ec74239_2671_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_221 ec74239_2671_1_223) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_659 P C (ec74239_2671_1_239 P C)

theorem ec74239_2671_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_80 P) ec74239_2671_1_53) (Nat.add ec74239_2671_1_220 ec74239_2671_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_520 P C (ec74239_2671_1_619 P C)

theorem ec74239_2671_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec74239_2671_1_406 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_84 P) ec74239_2671_1_53) (Nat.add ec74239_2671_1_190 ec74239_2671_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_591 P C (ec74239_2671_1_619 P C)

theorem ec74239_2671_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2671_1_91 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_80 P) ec74239_2671_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_230 ec74239_2671_1_280) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_504 P C (ec74239_2671_1_696 P C)

theorem ec74239_2671_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_230 ec74239_2671_1_280) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_726 P C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_2671_1_80 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec74239_2671_1_20 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)

theorem ec74239_2671_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.mul (Nat.succ (nat_lit 65535)) ec74239_2671_1_335) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_410 P C ec74239_2671_1_335 Bool.true (nat_lit 65535) (ec74239_2671_1_727 P C)

theorem ec74239_2671_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_313 ec74239_2671_1_300) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_637 P C (ec74239_2671_1_660 P C)

theorem ec74239_2671_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec74239_2671_1_99 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec74239_2671_1_84 P) ec74239_2671_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_205 ec74239_2671_1_270) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_570 P C (ec74239_2671_1_712 P C)

theorem ec74239_2671_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_205 ec74239_2671_1_270) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_738 P C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec74239_2671_1_84 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec74239_2671_1_11 P) ec74239_2671_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

theorem ec74239_2671_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.mul (Nat.succ (nat_lit 85899345264639)) ec74239_2671_1_324) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_410 P C ec74239_2671_1_324 Bool.true (nat_lit 85899345264639) (ec74239_2671_1_739 P C)

theorem ec74239_2671_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) ec74239_2671_1_336 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_327 ec74239_2671_1_336) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_417 P C ec74239_2671_1_327 ec74239_2671_1_336 Bool.true Bool.true (ec74239_2671_1_740 P C)

theorem ec74239_2671_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_337 ec74239_2671_1_354) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_710 P C (ec74239_2671_1_731 P C)

theorem ec74239_2671_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_327 ec74239_2671_1_336) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_741 P C (ec74239_2671_1_728 P C)

theorem ec74239_2671_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) ec74239_2671_1_371 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_361 ec74239_2671_1_371) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_417 P C ec74239_2671_1_361 ec74239_2671_1_371 Bool.true Bool.true (ec74239_2671_1_757 P C)

theorem ec74239_2671_1_764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_361 ec74239_2671_1_371) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_758 P C (ec74239_2671_1_751 P C)

theorem ec74239_2671_1_765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) ec74239_2671_1_395 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_389 ec74239_2671_1_395) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_417 P C ec74239_2671_1_389 ec74239_2671_1_395 Bool.true Bool.false (ec74239_2671_1_764 P C)

theorem ec74239_2671_1_769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_389 ec74239_2671_1_395) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_765 P C (ec74239_2671_1_761 P C)

theorem ec74239_2671_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2671_1_406 P C) (Nat.add ec74239_2671_1_421 ec74239_2671_1_422) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2671_1_767 P C (ec74239_2671_1_769 P C)

theorem ec74239_2671_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LT.lt.{0} Nat instLTNat ec74239_2671_1_22 (ec74239_2671_1_135 P C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LT.lt.{0} Nat instLTNat ec74239_2671_1_22 (ec74239_2671_1_135 P C))) ↦ ec74239_2671_1_430 P C (ec74239_2671_1_433 P C (ec74239_2671_1_771 P C ec74239_2671_1_390 ec74239_2671_1_403 Bool.true Bool.true (ec74239_2671_1_756 P C (ec74239_2671_1_771 P C ec74239_2671_1_341 ec74239_2671_1_364 Bool.false Bool.false (ec74239_2671_1_709 P C (ec74239_2671_1_702 P C (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt ec74239_2671_1_22 (ec74239_2671_1_135 P C) h))) (ec74239_2671_1_752 P C))) (ec74239_2671_1_768 P C)) (ec74239_2671_1_770 P C)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma precision_lo : 0 < P.prec C.T := by
  exact (@Classical.byContradiction (@LT.lt Nat instLTNat ec74239_2671_1_22 (ec74239_2671_1_135 P C)) (ec74239_2671_1_772 P C))

theorem ec74239_2838_1_12 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

theorem ec74239_2838_1_97 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec74239_2838_1_85) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec74239_2838_1_85 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec74239_2838_1_353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_23 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec74239_2838_1_94 (ec74239_2838_1_23 P) ec74239_2838_1_351 (ec74239_2838_1_97 P)

theorem ec74239_2838_1_358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_112 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_88 P) (ec74239_2838_1_112 P) ((ec74239_2838_1_87 P).2.1 ((ec74239_2838_1_66 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_23 P) (ec74239_2838_1_6 P) (ec74239_2838_1_353 P) (ec74239_2838_1_12 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec74239_2838_1_112 P) (ec74239_2838_1_88 P) (ec74239_2838_1_206 P))

theorem ec74239_2838_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_234 ec74239_2838_1_235) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_407 P C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec74239_2838_1_94 (ec74239_2838_1_23 P) (ec74239_2838_1_97 P) ec74239_2838_1_351)

theorem ec74239_2838_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 32211768115199)) ec74239_2838_1_295) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_295 Bool.false (nat_lit 32211768115199) (ec74239_2838_1_411 P C)

theorem ec74239_2838_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_236 ec74239_2838_1_183) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_521 P C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_2838_1_23 P) (ec74239_2838_1_6 P) (ec74239_2838_1_12 P) (ec74239_2838_1_353 P))

theorem ec74239_2838_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 32211768115199)) ec74239_2838_1_276) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_276 Bool.false (nat_lit 32211768115199) (ec74239_2838_1_528 P C)

theorem ec74239_2838_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_278 ec74239_2838_1_292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_278 ec74239_2838_1_292 Bool.false Bool.false (ec74239_2838_1_533 P C)

theorem ec74239_2838_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_203 ec74239_2838_1_284) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_566 P C ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec74239_2838_1_147 P) (ec74239_2838_1_109 P) Bool.false (nat_lit 2) (nat_lit 1) (ec74239_2838_1_144 P) (@Eq.refl.{1} Bool Bool.true)).1 (ec74239_2838_1_358 P))

theorem ec74239_2838_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638399)) ec74239_2838_1_310) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_310 Bool.false (nat_lit 1638399) (ec74239_2838_1_567 P C)

theorem ec74239_2838_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_272 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_312 ec74239_2838_1_272) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_312 ec74239_2838_1_272 Bool.false Bool.false (ec74239_2838_1_570 P C)

theorem ec74239_2838_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_278 ec74239_2838_1_292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_536 P C (ec74239_2838_1_447 P C)

theorem ec74239_2838_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_167 ec74239_2838_1_169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_587 P C (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.1

theorem ec74239_2838_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.mul (Nat.succ (nat_lit 1638374)) ec74239_2838_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_368 P C ec74239_2838_1_247 Bool.false (nat_lit 1638374) (ec74239_2838_1_588 P C)

theorem ec74239_2838_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_257 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_250 ec74239_2838_1_257) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_250 ec74239_2838_1_257 Bool.false Bool.false (ec74239_2838_1_591 P C)

theorem ec74239_2838_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_253 ec74239_2838_1_296) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_599 P C (ec74239_2838_1_415 P C)

theorem ec74239_2838_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_250 ec74239_2838_1_257) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_593 P C (ec74239_2838_1_579 P C)

theorem ec74239_2838_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_318 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_313 ec74239_2838_1_318) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_313 ec74239_2838_1_318 Bool.false Bool.false (ec74239_2838_1_621 P C)

theorem ec74239_2838_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_252 ec74239_2838_1_319) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_597 P C (ec74239_2838_1_609 P C)

theorem ec74239_2838_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_341 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_329 ec74239_2838_1_341) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_329 ec74239_2838_1_341 Bool.false Bool.true (ec74239_2838_1_624 P C)

theorem ec74239_2838_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_313 ec74239_2838_1_318) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_622 P C (ec74239_2838_1_615 P C)

theorem ec74239_2838_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_326 ec74239_2838_1_320) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_632 P C (ec74239_2838_1_580 P C)

theorem ec74239_2838_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_316 ec74239_2838_1_334) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_629 P C (ec74239_2838_1_633 P C)

theorem ec74239_2838_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_359 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_345 ec74239_2838_1_359) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_345 ec74239_2838_1_359 Bool.true Bool.false (ec74239_2838_1_636 P C)

theorem ec74239_2838_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_329 ec74239_2838_1_341) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_625 P C (ec74239_2838_1_634 P C)

theorem ec74239_2838_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_377 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_354 ec74239_2838_1_377) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_354 ec74239_2838_1_377 Bool.true Bool.true (ec74239_2838_1_638 P C)

theorem ec74239_2838_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_345 ec74239_2838_1_359) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_637 P C (ec74239_2838_1_635 P C)

theorem ec74239_2838_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) ec74239_2838_1_379 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_2838_1_364 P C) (Nat.add ec74239_2838_1_378 ec74239_2838_1_379) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_2838_1_374 P C ec74239_2838_1_378 ec74239_2838_1_379 Bool.true Bool.true (ec74239_2838_1_640 P C)

theorem ec74239_2838_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_2838_1_104 P) (ec74239_2838_1_38 P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C))) ↦ (ec74239_2838_1_117 P C).1 (ec74239_2838_1_105 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec74239_2838_1_643 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_2838_1_643 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec74239_2838_1_655 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec74239_2838_1_189 P C).1 ((ec74239_2838_1_165 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_147 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec74239_2838_1_22 (ec74239_2838_1_219 P) (Nat.add ec74239_2838_1_64 ec74239_2838_1_73) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_147 P) (nat_lit 0) (ec74239_2838_1_31 ec74239_2838_1_7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec74239_2838_1_230 P)) (ec74239_2838_1_229 P ec74239_2838_1_7 (ec74239_2838_1_147 P) (ec74239_2838_1_118 P) (ec74239_2838_1_231 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec74239_2838_1_230 P) ec74239_2838_1_64 ec74239_2838_1_73 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec74239_2838_1_230 P) ec74239_2838_1_58 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec74239_2838_1_230 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_112 P) (nat_lit 0) ec74239_2838_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec74239_2838_1_230 P)) (ec74239_2838_1_232 P (nat_lit 1) (ec74239_2838_1_112 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec74239_2838_1_315 P)) (ec74239_2838_1_358 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_2838_1_230 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec74239_2838_1_112 P)) (ec74239_2838_1_147 P) ec74239_2838_1_52 ec74239_2838_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_2838_1_230 P) (ec74239_2838_1_112 P) ec74239_2838_1_44 (nat_lit 2) (ec74239_2838_1_229 P (nat_lit 1) (ec74239_2838_1_112 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec74239_2838_1_315 P))) (ec74239_2838_1_232 P ec74239_2838_1_7 (ec74239_2838_1_147 P) (ec74239_2838_1_118 P) (ec74239_2838_1_231 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_2838_1_147 P) (ec74239_2838_1_109 P) Bool.false (nat_lit 2) (nat_lit 0) (ec74239_2838_1_144 P)))))) (ec74239_2838_1_21 P))) (ec74239_2838_1_661 P C h)))

theorem ec74239_2838_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 6528849103574016) ec74239_2838_1_145 (ec74239_2838_1_360 P C) (Nat.add ec74239_2838_1_378 ec74239_2838_1_379) (ec74239_2838_1_641 P C (ec74239_2838_1_639 P C (ec74239_2838_1_656 P C ec74239_2838_1_346 ec74239_2838_1_344 Bool.false Bool.true (ec74239_2838_1_656 P C ec74239_2838_1_332 ec74239_2838_1_328 Bool.false Bool.false (ec74239_2838_1_656 P C ec74239_2838_1_300 ec74239_2838_1_311 Bool.false Bool.false (ec74239_2838_1_652 P C ec74239_2838_1_298 Bool.false (nat_lit 1638399) (ec74239_2838_1_390 P C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_2838_1_642 P C) (ec74239_2838_1_646 P C) (ec74239_2838_1_654 P C) (ec74239_2838_1_658 P C h)))) (ec74239_2838_1_652 P C ec74239_2838_1_309 Bool.false (nat_lit 1638399) (ec74239_2838_1_569 P C ((ec74239_2838_1_648 P C).2.2.2.2.2.1 (ec74239_2838_1_659 P C h))))) (ec74239_2838_1_573 P C (ec74239_2838_1_652 P C ec74239_2838_1_268 Bool.false (nat_lit 1638399) (ec74239_2838_1_550 P C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec74239_2838_1_647 P C) (ec74239_2838_1_655 P C) (ec74239_2838_1_650 P C) (ec74239_2838_1_660 P C h)))))) (ec74239_2838_1_656 P C ec74239_2838_1_330 ec74239_2838_1_327 Bool.false Bool.true (ec74239_2838_1_656 P C ec74239_2838_1_304 ec74239_2838_1_308 Bool.false Bool.false (ec74239_2838_1_652 P C ec74239_2838_1_303 Bool.false (nat_lit 1638399) (ec74239_2838_1_606 P C ((ec74239_2838_1_653 P C).2.2.2.2.1 (ec74239_2838_1_661 P C h)))) (ec74239_2838_1_652 P C ec74239_2838_1_307 Bool.false (nat_lit 1638399) (ec74239_2838_1_601 P C ((ec74239_2838_1_165 P).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec74239_2838_1_170 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_2838_1_170 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec74239_2838_1_655 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_2838_1_170 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec74239_2838_1_643 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec74239_2838_1_655 P C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec74239_2838_1_653 P C).1 (ec74239_2838_1_651 P C)) (ec74239_2838_1_661 P C h))))))) (ec74239_2838_1_656 P C ec74239_2838_1_283 ec74239_2838_1_306 Bool.true Bool.false (ec74239_2838_1_652 P C ec74239_2838_1_281 Bool.true (nat_lit 1638399) (ec74239_2838_1_482 P C (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec74239_2838_1_649 P C) (ec74239_2838_1_642 P C) (ec74239_2838_1_657 P C h) (ec74239_2838_1_662 P C h)))) (ec74239_2838_1_652 P C ec74239_2838_1_305 Bool.false (nat_lit 1638399) (ec74239_2838_1_604 P C ((ec74239_2838_1_645 P C).2.2.2.2.2.2.1 (ec74239_2838_1_662 P C h))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma precision_hi : (P.prec C.T : ℝ) ≤ exp (-9 * P.X) * C.q := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec74239_2838_1_129 P C) (ec74239_2838_1_127 P C)) (ec74239_2838_1_663 P C))

theorem ec74239_3176_1_992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec74239_3176_1_557 P) (Nat.add ec74239_3176_1_195 ec74239_3176_1_90) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec74239_3176_1_557 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec74239_3176_1_84 P)) (ec74239_3176_1_403 P) ec74239_3176_1_195 ec74239_3176_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec74239_3176_1_557 P) (ec74239_3176_1_84 P) ec74239_3176_1_146 (nat_lit 8) (ec74239_3176_1_547 P ec74239_3176_1_19 (ec74239_3176_1_84 P) (ec74239_3176_1_440 P) (ec74239_3176_1_550 P))) (ec74239_3176_1_558 P (nat_lit 1) (ec74239_3176_1_403 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec74239_3176_1_805 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec74239_3176_1_403 P) (ec74239_3176_1_84 P) Bool.false (nat_lit 8) (nat_lit 0) (ec74239_3176_1_387 P))

theorem ec74239_3176_1_1504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_514 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_72 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_514 P) → @LT.lt.{0} Real Real.instLT (ec74239_3176_1_72 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_3176_1_514 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_72 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_3176_1_514 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec74239_3176_1_72 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_514 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_72 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_514 P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_72 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_514 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_72 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_514 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_72 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_514 P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_514 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_72 P C) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_72 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_514 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_72 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_514 P) (ec74239_3176_1_72 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_514 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_72 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_568 P C

theorem ec74239_3176_1_1505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_635 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_429 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_635 P C) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_429 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_635 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_429 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_635 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_429 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_635 P C) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_635 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_429 P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_429 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_635 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_429 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_635 P C) (ec74239_3176_1_429 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_635 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_429 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_737 P C

theorem ec74239_3176_1_1506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_81 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_81 P C) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_81 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_81 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_81 P C) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_81 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_81 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_81 P C) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_81 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_226 P C

theorem ec74239_3176_1_1509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.ABC.Scale.gamma (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.T P C)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_29 P C

theorem ec74239_3176_1_1510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_319 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_274 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_319 P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_274 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_319 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_274 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_319 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_274 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_319 P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_319 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_274 P C) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_274 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_319 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_274 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_319 P) (ec74239_3176_1_274 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_319 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_274 P C)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_464 P C

theorem ec74239_3176_1_1515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_292 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_485 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_292 P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_485 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_292 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_485 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_3176_1_292 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_485 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_292 P) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_292 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_3176_1_485 P C) → @LE.le.{0} Real Real.instLE (ec74239_3176_1_485 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_292 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_485 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_3176_1_292 P) (ec74239_3176_1_485 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_292 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_3176_1_485 P C)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec74239_3176_1_621 P C

theorem ec74239_3176_1_1516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C)) → @LT.lt.{0} Real Real.instLT (ec74239_3176_1_742 P C) (ec74239_3176_1_542 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (h : Not (@LE.le.{0} Real Real.instLE (ec74239_3176_1_542 P C) (ec74239_3176_1_742 P C))) ↦ ec74239_3176_1_553 P C (ec74239_3176_1_742 P C) h

end Setup

variable {P} {ι : Type} [Fintype ι]

variable {x y z : ι → Mask P} {R S : Matrix ι ι ℤ} {d e : ℝ} {C : Setup P} {i : Label P}

theorem transport_trans (t : BoundedTransport C i x y R d) (u : BoundedTransport C i y z S e) :
    BoundedTransport C i x z (S * R) (d + e) := by
  rw [BoundedTransport, add_mul]
  exact t.trans u

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportFamilies
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruent families of transport matrices

Each helper matrix must agree with the target modulo `C.modulus i`.
The leakage bound is common to all labels. The height allowance
scales with the rate at each label.

These conditions are preserved by composition, reindexing, forming
block diagonal matrices and translating the masks on the left.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ] {C : Setup P}

namespace CongruentTransport

variable {x y z : Label P → ι → Mask P} {l l' : ℝ}

/-- Combine a target matrix with independent congruent matrices at each helper. -/
theorem mk {R₀ : Matrix ι ι ℤ}
    (target : BoundedTransport C P.star (x P.star) (y P.star) R₀ l)
    (helper : ∀ i, i ≠ P.star → ∃ R, BoundedTransport C i (x i) (y i) R l ∧
      red (C.modulus i) R = red (C.modulus i) R₀) :
    CongruentTransport C x y l := by
  choose R h c using helper
  refine ⟨fun i => if hi : i = P.star then R₀ else R i hi, fun i => ?_, fun i => ?_⟩
  all_goals dsimp only
  · split
    · subst i; exact target
    · exact h i _
  · by_cases hi : i = P.star
    · subst i; rfl
    · rw [dite_eq_right hi, dite_eq_left rfl, c]

/-- The height and leakage bounds add under composition at each label. -/
theorem trans (t : CongruentTransport C x y l) (u : CongruentTransport C y z l') :
    CongruentTransport C x z (l + l') := by
  obtain ⟨R, g, c⟩ := t
  obtain ⟨S, g', c'⟩ := u
  refine ⟨fun i => S i * R i, fun i => transport_trans (g i) (g' i), fun i => ?_⟩
  rw [red_mul, red_mul, c i, c' i]

/-- Reindex the two endpoints independently (but throughout all scenarios). -/
theorem reindex (t : CongruentTransport C x y l) (e f : κ ≃ ι) :
    CongruentTransport C (fun i => x i ∘ e) (fun i => y i ∘ f) l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨fun i => (R i).submatrix f e, fun i => (g i).reindex e f,
    fun i => congrArg (·.submatrix f e) (c i)⟩

/-- Parallelize over the right index. -/
theorem batch_right {x y : Label P → ι × κ → Mask P}
    (t : ∀ k : κ, CongruentTransport C (fun i j => x i (j, k)) (fun i j => y i (j, k)) l) :
    CongruentTransport C x y l := by
  classical
  choose R g c using t
  refine ⟨fun i => Matrix.blockDiagonal fun k => R k i,
    fun i => Good.blockDiagonal fun k => g k i, fun i => ?_⟩
  rw [red_blockDiagonal, red_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun k => c k i)

/-- Parallelize over the left index. -/
theorem batch {x y : Label P → ι × κ → Mask P}
    (t : ∀ j : ι, CongruentTransport C (fun i k => x i (j, k)) (fun i k => y i (j, k)) l) :
    CongruentTransport C x y l := by
  have u : CongruentTransport C (fun i => x i ∘ Prod.swap) (fun i => y i ∘ Prod.swap) l :=
    batch_right t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

/-- Reuse a single trip in all scenarios. -/
theorem of_trip {x y : ι → Mask P} {h : ℝ}
    (t : Trip C.W x y h l) (hh : ∀ i, h ≤ l * C.rate i) :
    CongruentTransport C (fun _ => x) (fun _ => y) l := by
  obtain ⟨R, g⟩ := t
  exact ⟨fun _ => R, fun i => g.mono (hh i) le_rfl, fun _ => rfl⟩

/-- Translate masks on the left, scenario by scenario. -/
theorem leftTranslate (t : CongruentTransport C x y l) (a : Label P → Mask P) :
    CongruentTransport C (fun i j => a i * x i j) (fun i j => a i * y i j) l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨R, fun i => (g i).leftTranslate (a i), c⟩

end CongruentTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FoldableTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous transport between encoded lists

Each label has a mask encoding with an extra index for padding. A list
indexed by `ι` gives an encoded list indexed by `ι × B`, where `B` indexes
the padding. We require congruent transports in both directions even
after arbitrary left translation of the input lists before encoding.
The construction is compatible with independent transports on blocks.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {C : Setup P} {f : Label P → Mask P → B → Mask P}
  {x y z : ι → Mask P} {l l' : ℝ}

namespace FoldableTransport

theorem symm (t : FoldableTransport C f x y l) : FoldableTransport C f y x l :=
  ⟨t.backward, t.forward⟩

theorem trans (s : FoldableTransport C f x y l) (t : FoldableTransport C f y z l') :
    FoldableTransport C f x z (l + l') := by
  refine ⟨fun u => (s.forward u).trans (t.forward u), fun u => ?_⟩
  rw [add_comm l]
  exact (t.backward u).trans (s.backward u)

theorem reindex (t : FoldableTransport C f x y l) (e d : κ ≃ ι) :
    FoldableTransport C f (x ∘ e) (y ∘ d) l :=
  ⟨fun u => (t.forward u).reindex (e.prodCongr (.refl B)) (d.prodCongr (.refl B)),
    fun u => (t.backward u).reindex (d.prodCongr (.refl B)) (e.prodCongr (.refl B))⟩

lemma batch_encoded {x y : ι × κ → Mask P} {u : Mask P}
    (t : ∀ j : ι, CongruentTransport C
      (encode f u fun k => x (j, k)) (encode f u fun k => y (j, k)) l) :
    CongruentTransport C (encode f u x) (encode f u y) l := by
  let e := Equiv.prodAssoc ι κ B
  have v : CongruentTransport C
      (fun i => encode f u x i ∘ e.symm) (fun i => encode f u y i ∘ e.symm) l :=
    CongruentTransport.batch t
  exact v.reindex e e

theorem batch {x y : ι × κ → Mask P}
    (t : ∀ j : ι, FoldableTransport C f (fun k => x (j, k)) (fun k => y (j, k)) l) :
    FoldableTransport C f x y l :=
  ⟨fun u => batch_encoded fun j => (t j).forward u,
   fun u => batch_encoded fun j => (t j).backward u⟩

theorem leftTranslate (t : FoldableTransport C f x y l) (a : Mask P) :
    FoldableTransport C f (fun j => a * x j) (fun j => a * y j) l := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · unfold encode
    simp only [← mul_assoc]
    exact t.forward (u * a)
  · unfold encode
    simp only [← mul_assoc]
    exact t.backward (u * a)

theorem batch_right {x y : ι × κ → Mask P}
    (t : ∀ k : κ, FoldableTransport C f (fun j => x (j, k)) (fun j => y (j, k)) l) :
    FoldableTransport C f x y l := by
  have u : FoldableTransport C f (x ∘ Prod.swap) (y ∘ Prod.swap) l := batch t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

/-- Repeat lists evenly. -/
theorem replicate (t : FoldableTransport C f x y l)
    {p : κ → ι} (hp : EvenFibers p) :
    FoldableTransport C f (x ∘ p) (y ∘ p) l := by
  obtain ⟨e, he⟩ := hp.exists_prod
  have u : FoldableTransport C f
      (x ∘ (Prod.fst : ι × Fin (Fintype.card κ / Fintype.card ι) → ι)) (y ∘ Prod.fst) l :=
    batch_right fun _ => t
  simpa only [Function.comp_def, he] using u.reindex e e

end FoldableTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

/-- Admissible range for the interpolation parameter. -/
def InterpolationScale (P : ProbeParameters) (f : ℝ) : Prop :=
  exp (-P.X / 5) ≤ f ∧ f ≤ exp (-(P.σ.S ^ 230))

end

open Hermite Filter

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_IdentityCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transports reducing to the identity

The transport calculus of `ABC.Effective.Fold.IdTrip` applies with
modulus `C.modulus a` and height allowance `e * C.rate a` at label `a`.
Conjugating a matrix by a matching permutation preserves its reduction
to the identity.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace IdentityTransport

variable {C : Setup P} {a : Label P} {x y z : ι → Mask P} {e e' : ℝ}

/-- Constructor using one `DecidableEq` instance. -/
theorem mk [d : DecidableEq ι] {R : Matrix ι ι ℤ}
    (good : BoundedTransport C a x y R e) (red_eq : red (C.modulus a) R = 1) : IdentityTransport C a x y e :=
  ABC.Effective.Fold.IdTrip.mk good red_eq

theorem trans (t : IdentityTransport C a x y e) (u : IdentityTransport C a y z e') :
    IdentityTransport C a x z (e + e') := by
  unfold IdentityTransport
  rw [add_mul]
  exact ABC.Effective.Fold.IdTrip.trans t u

/-- Batch repairs indexed by the first factor. -/
theorem batch {x y : ι × κ → Mask P}
    (t : ∀ i, IdentityTransport C a (fun k => x (i, k)) (fun k => y (i, k)) e) :
    IdentityTransport C a x y e :=
  ABC.Effective.Fold.IdTrip.batch t

end IdentityTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

theorem ec98438_982_1_198 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98438_982_1_72 ec98438_982_1_52) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_180 g ec98438_982_1_52 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec98438_982_1_164 g) (ec98438_982_1_197 g)

theorem ec98438_982_1_206 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) ec98438_982_1_163 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_148 ec98438_982_1_163) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_148 ec98438_982_1_163 Bool.false Bool.false (ec98438_982_1_186 g ec98438_982_1_144 Bool.false (nat_lit 163839) (ec98438_982_1_185 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec98438_982_1_100 ec98438_982_1_106 (ec98438_982_1_182 g ec98438_982_1_52 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec98438_982_1_164 g) (ec98438_982_1_197 g)) (ec98438_982_1_180 g ec98438_982_1_56 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec98438_982_1_166 g) (ec98438_982_1_196 g)) (@ec98438_982_1_3 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_size g))))

theorem ec98438_982_1_207 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec98438_982_1_101 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_97 ec98438_982_1_99) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_185 g ec98438_982_1_101 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec98438_982_1_97 ec98438_982_1_99 (ec98438_982_1_182 g ec98438_982_1_44 ec98438_982_1_101 (ec98438_982_1_160 g) (ec98438_982_1_199 g)) (ec98438_982_1_198 g)

theorem ec98438_982_1_208 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_97 ec98438_982_1_99) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_207 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec98438_982_1_210 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.mul (Nat.succ (nat_lit 163836)) ec98438_982_1_139) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_186 g ec98438_982_1_139 Bool.false (nat_lit 163836) (ec98438_982_1_208 g)

theorem ec98438_982_1_211 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98438_982_1_181 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec98438_982_1_39) (Nat.add ec98438_982_1_99 ec98438_982_1_83) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec98438_982_1_181 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec98438_982_1_39 ec98438_982_1_99 ec98438_982_1_83 (ec98438_982_1_198 g) (ec98438_982_1_183 g ec98438_982_1_29 ec98438_982_1_80 (nat_lit 1048576) (ec98438_982_1_203 g))

theorem ec98438_982_1_212 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec98438_982_1_101 ec98438_982_1_41 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_86 ec98438_982_1_96) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_190 g ec98438_982_1_41 ec98438_982_1_101 ec98438_982_1_86 ec98438_982_1_96 (ec98438_982_1_187 g ec98438_982_1_29 ec98438_982_1_78 (nat_lit 10000000000) (ec98438_982_1_182 g ec98438_982_1_7 ec98438_982_1_29 (ec98438_982_1_77 g) (ec98438_982_1_202 g))) (ec98438_982_1_180 g ec98438_982_1_44 ec98438_982_1_101 (ec98438_982_1_160 g) (ec98438_982_1_199 g))

theorem ec98438_982_1_213 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_86 ec98438_982_1_96) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_212 g ec98438_982_1_146

theorem ec98438_982_1_214 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.mul (Nat.succ (nat_lit 163836)) ec98438_982_1_135) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_186 g ec98438_982_1_135 Bool.false (nat_lit 163836) (ec98438_982_1_213 g)

theorem ec98438_982_1_216 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) ec98438_982_1_150 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_138 ec98438_982_1_150) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_138 ec98438_982_1_150 Bool.false Bool.false (ec98438_982_1_214 g)

theorem ec98438_982_1_221 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_94 ec98438_982_1_142) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_94 ec98438_982_1_142 Bool.true Bool.false (ec98438_982_1_186 g ec98438_982_1_84 Bool.true (nat_lit 1638369996854271) (ec98438_982_1_189 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98438_982_1_29 (nat_lit 0) ec98438_982_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec98438_982_1_181 g)) (ec98438_982_1_203 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec98438_982_1_210 g)

theorem ec98438_982_1_222 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec98438_982_1_16 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec98438_982_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_89 ec98438_982_1_137) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_189 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec98438_982_1_16 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec98438_982_1_39) ec98438_982_1_89 ec98438_982_1_137 (ec98438_982_1_187 g (ec98438_982_1_16 g) ec98438_982_1_82 (nat_lit 65536) (ec98438_982_1_182 g ec98438_982_1_22 (ec98438_982_1_16 g) (ec98438_982_1_103 g) (ec98438_982_1_201 g))) (ec98438_982_1_211 g)

theorem ec98438_982_1_223 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_89 ec98438_982_1_137) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_222 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec98438_982_1_193 g)))

theorem ec98438_982_1_224 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.mul (Nat.succ (nat_lit 2)) ec98438_982_1_157) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_186 g ec98438_982_1_157 Bool.true (nat_lit 2) (ec98438_982_1_223 g)

theorem ec98438_982_1_226 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) ec98438_982_1_159 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_158 ec98438_982_1_159) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_158 ec98438_982_1_159 Bool.true Bool.true (ec98438_982_1_224 g)

theorem ec98438_982_1_228 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_138 ec98438_982_1_150) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_216 g (ec98438_982_1_186 g ec98438_982_1_147 Bool.false (nat_lit 16383) (ec98438_982_1_190 g (ec98438_982_1_114 g) (ec98438_982_1_128 g) ec98438_982_1_117 ec98438_982_1_92 (ec98438_982_1_182 g ec98438_982_1_65 (ec98438_982_1_114 g) (ec98438_982_1_174 g) (ec98438_982_1_192 g)) (ec98438_982_1_180 g ec98438_982_1_35 (ec98438_982_1_128 g) (ec98438_982_1_124 g) (ec98438_982_1_200 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec98438_982_1_126 g) (ec98438_982_1_109 g) (ec98438_982_1_162 g))))

theorem ec98438_982_1_229 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_148 ec98438_982_1_163) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_206 g (ec98438_982_1_228 g)

theorem ec98438_982_1_230 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_158 ec98438_982_1_159) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_226 g (ec98438_982_1_221 g)

theorem ec98438_982_1_231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) ec98438_982_1_171 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_169 ec98438_982_1_171) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_169 ec98438_982_1_171 Bool.true Bool.false (ec98438_982_1_230 g)

theorem ec98438_982_1_232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_169 ec98438_982_1_171) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_231 g (ec98438_982_1_229 g)

theorem ec98438_982_1_233 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) ec98438_982_1_191 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98438_982_1_181 g) (Nat.add ec98438_982_1_177 ec98438_982_1_191) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec98438_982_1_184 g ec98438_982_1_177 ec98438_982_1_191 Bool.true Bool.true (ec98438_982_1_232 g)

theorem ec98438_982_1_234 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (ec98438_982_1_105 g (ec98438_982_1_125 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (ec98438_982_1_105 g (ec98438_982_1_125 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 6553480003276788) ec98438_982_1_72 (ec98438_982_1_176 g) (Nat.add ec98438_982_1_177 ec98438_982_1_191) (ec98438_982_1_233 g (ec98438_982_1_227 g (ec98438_982_1_209 g (ec98438_982_1_220 g (ec98438_982_1_186 g ec98438_982_1_141 Bool.true (nat_lit 16383) (ec98438_982_1_189 g (ec98438_982_1_128 g) (ec98438_982_1_98 g) ec98438_982_1_91 ec98438_982_1_112 (ec98438_982_1_182 g ec98438_982_1_35 (ec98438_982_1_128 g) (ec98438_982_1_124 g) (ec98438_982_1_200 g)) (ec98438_982_1_180 g ec98438_982_1_61 (ec98438_982_1_98 g) (ec98438_982_1_168 g) (ec98438_982_1_195 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec98438_982_1_126 g) (ec98438_982_1_93 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec98438_982_1_93 g) (ec98438_982_1_125 g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98438_982_1_109 g) (ec98438_982_1_126 g) ((ec98438_982_1_107 g).2.1 ((ec98438_982_1_87 g).1 ((ec98438_982_1_55 g).1 (ec98438_982_1_193 g)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec98438_982_1_126 g) (ec98438_982_1_109 g) (ec98438_982_1_162 g)))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec98438_982_1_235 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec98438_982_1_105 g (ec98438_982_1_125 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (ec98438_982_1_105 g (ec98438_982_1_125 g)) (ec98438_982_1_234 g)

theorem ec98438_982_1_236 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec98438_982_1_105 g (ec98438_982_1_58 (ec98438_982_1_53 (ec98438_982_1_10 g) ec98438_982_1_27)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (ec98438_982_1_105 g (ec98438_982_1_58 (ec98438_982_1_53 (ec98438_982_1_10 g) ec98438_982_1_27))) (ec98438_982_1_105 g (ec98438_982_1_125 g)) (@id.{0} (@Eq.{1} Prop (ec98438_982_1_105 g (ec98438_982_1_58 (ec98438_982_1_53 (ec98438_982_1_10 g) ec98438_982_1_27))) (ec98438_982_1_105 g (ec98438_982_1_125 g))) (@ec98438_982_1_1 (ec98438_982_1_10 g) (ec98438_982_1_66 g) (fun (_a : Real) ↦ ec98438_982_1_105 g (ec98438_982_1_58 (ec98438_982_1_53 _a ec98438_982_1_27))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale_S g))) (ec98438_982_1_235 g)

theorem ec98438_982_1_237 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ec98438_982_1_105 g (ec98438_982_1_0 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @id.{0} (ec98438_982_1_105 g (ec98438_982_1_0 g)) (ec98438_982_1_236 g)

theorem ec98438_982_1_238 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_982_1_17 T) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_982_1_93 g) (ec98438_982_1_17 T)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_982_1_0 g) (ec98438_982_1_17 T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @mul_le_mul_of_nonneg_right.{0} Real Real.instMul Real.instZero Real.instPreorder (ec98438_982_1_17 T) (ec98438_982_1_93 g) (ec98438_982_1_0 g) (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (ec98438_982_1_237 g)

theorem ec98438_982_1_239 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_982_1_93 g) (ec98438_982_1_17 T)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98438_982_1_0 g) (ec98438_982_1_17 T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec98438_982_1_238 g T (ec98438_982_1_59 T)

theorem ec98438_982_1_240 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec98438_982_1_57 g T) (ec98438_982_1_121 g T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec98438_982_1_57 g T) (ec98438_982_1_57 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @add_le_add.{0} Real Real.instAdd Real.instPreorder ec98438_982_1_28 ec98438_982_1_21 (ec98438_982_1_57 g T) (ec98438_982_1_57 g T) (ec98438_982_1_121 g T) (ec98438_982_1_57 g T) (@le_rfl.{0} Real Real.instPreorder (ec98438_982_1_57 g T)) (ec98438_982_1_239 g T)

theorem ec98438_982_1_241 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), ec98438_982_1_140 g T (ec98438_982_1_95 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Eq.mpr.{0} (ec98438_982_1_140 g T (ec98438_982_1_95 g T)) (ec98438_982_1_140 g T (ec98438_982_1_119 g T)) (@id.{0} (@Eq.{1} Prop (ec98438_982_1_140 g T (ec98438_982_1_95 g T)) (ec98438_982_1_140 g T (ec98438_982_1_119 g T))) (@ec98438_982_1_1 (ec98438_982_1_95 g T) (ec98438_982_1_119 g T) (fun (_a : Real) ↦ ec98438_982_1_140 g T _a) (@add_mul.{0} Real Real.instMul ec98438_982_1_43 (@Distrib.rightDistribClass.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (ec98438_982_1_0 g) (ec98438_982_1_0 g) (ec98438_982_1_17 T)))) (ec98438_982_1_240 g T)

theorem ec98438_982_1_242 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), ec98438_982_1_140 g T (ec98438_982_1_81 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Eq.mpr.{0} (ec98438_982_1_140 g T (ec98438_982_1_81 g T)) (ec98438_982_1_140 g T (ec98438_982_1_95 g T)) (@id.{0} (@Eq.{1} Prop (ec98438_982_1_140 g T (ec98438_982_1_81 g T)) (ec98438_982_1_140 g T (ec98438_982_1_95 g T))) (@ec98438_982_1_1 (@ec98438_982_1_14 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec98438_982_1_37)) (@ec98438_982_1_4 (@ec98438_982_1_12 ec98438_982_1_49 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (ec98438_982_1_0 g)) (ec98438_982_1_68 g) (fun (_a : Real) ↦ ec98438_982_1_140 g T (ec98438_982_1_32 _a (ec98438_982_1_17 T))) (@two_mul.{0} Real ec98438_982_1_2 (ec98438_982_1_0 g)))) (ec98438_982_1_241 g T)

theorem ec98438_982_1_243 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec98438_982_1_33 (ec98438_982_1_116 g T) (ec98438_982_1_40 g v T)) (ec98438_982_1_81 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) ↦ @ec98438_982_1_3 (ec98438_982_1_33 (ec98438_982_1_116 g T) (ec98438_982_1_40 g v T)) (ec98438_982_1_136 g T) (ec98438_982_1_81 g T) (@add_le_add.{0} Real Real.instAdd (@PartialOrder.toPreorder.{0} Real ec98438_982_1_46) ec98438_982_1_28 ec98438_982_1_21 (ec98438_982_1_116 g T) (ec98438_982_1_57 g T) (ec98438_982_1_40 g v T) (ec98438_982_1_121 g T) (@Nat.floor_le.{0} Real Real.semiring Real.linearOrder ec98438_982_1_26 (ec98438_982_1_57 g T) (@mul_nonneg.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring) (ec98438_982_1_0 g) (ec98438_982_1_17 T) ec98438_982_1_5 (@IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@le_of_lt.{0} Real ec98438_982_1_5 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98438_982_1_0 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rho_pos g)) (ec98438_982_1_59 T))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels.prec_le g v T)) (ec98438_982_1_242 g T)

theorem ec98438_982_1_244 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat), ec98438_982_1_34 (ec98438_982_1_51 (ec98438_982_1_62 g v T)) (ec98438_982_1_81 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (v : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels g) (T : Nat) ↦ @Eq.mpr.{0} (ec98438_982_1_34 (ec98438_982_1_51 (ec98438_982_1_62 g v T)) (ec98438_982_1_81 g T)) (ec98438_982_1_34 (ec98438_982_1_118 g v T) (ec98438_982_1_81 g T)) (@id.{0} (@Eq.{1} Prop (ec98438_982_1_34 (ec98438_982_1_51 (ec98438_982_1_62 g v T)) (ec98438_982_1_81 g T)) (ec98438_982_1_34 (ec98438_982_1_118 g v T) (ec98438_982_1_81 g T))) (@ec98438_982_1_1 (ec98438_982_1_48 (ec98438_982_1_62 g v T)) (ec98438_982_1_118 g v T) (fun (_a : Real) ↦ ec98438_982_1_34 _a (ec98438_982_1_81 g T)) (@Nat.cast_add.{0} Real ec98438_982_1_19 (ec98438_982_1_13 g T) (ec98438_982_1_23 g v T)))) (ec98438_982_1_243 g v T)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma room : g.shallow T + v.params.prec T ≤ g.depth T := by
  exact (@Nat.le_floor Real Real.semiring Real.partialOrder ec98438_982_1_26 (ec98438_982_1_81 g T) (ec98438_982_1_62 g v T) (ec98438_982_1_244 g v T))

/-- Column mixing makes both probes simulate the target probes, while remaining tiny. -/
theorem simulate (hT : 0 < T) {i} (hi : i ≠ v.star) :
    ∃ M : Matrix (g.Deep T) (g.Col T) ℤ,
      (∀ a b c, |((g.full T (v.z i) a * M) b c : ℝ)| ≤
        exp (exp (-160 * g.size) * T * g.height)) ∧
      ∀ a b c, (g.full T (v.z i) a * M) b c ≡
        g.full T g.z₀ a b (g.inc T c) [ZMOD (v.prime i : ℤ) ^ v.params.prec T] := by
  have ha (t) : (v.prime i : ℤ) ∣ (g.z₀ - v.z i) t := by
    rw [Pi.sub_apply, dvd_sub_comm]
    exact (dvd_pow_self _ (NeZero.ne g.s)).trans (v.sim i t)
  obtain ⟨M, hM, hp⟩ := Probe.shift_matrix (v.room T)
    (Nat.cast_pos.mpr (v.prime_prime i).pos) ha
  refine ⟨M, v.mixed_tiny T hT hi M hM, fun a b c ↦ ?_⟩
  by_cases h : b.1 = a
  · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_left h]
    refine (hp _ _).trans ?_
    rw [translate_translate, sub_add_cancel]
    rfl
  · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_right h, zero_mul,
      Finset.sum_const_zero]
    rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbesOfJetAgreement
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certified probes from agreeing jets

We choose helpers once. At each sufficiently large Taylor degree they yield
probes admitting certificates in arbitrarily large characteristics.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Filter JetAgreement

theorem gives (g : JetAgreement) [DecidableEq g.σ] (v : g.Labels) :
    v.inputs.GivesProbes := by
  obtain ⟨growth, hg⟩ := g.dimensions
  refine ⟨growth, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (Fintype.card g.σ), hg] with T hT ⟨hr, hc, ha⟩
  have ht : 0 < T := Fintype.card_pos.trans_le hT
  choose M tiny sim using fun i hi ↦ v.simulate T ht (i := i) hi
  let f (i) (a) : Matrix (g.Row T) (g.Col T) ℤ :=
    if h : i = v.star then (g.full T g.z₀ a).submatrix id (g.inc T)
    else g.full T (v.z i) a * M i h
  have hstar (a) : f v.star a = (g.full T g.z₀ a).submatrix id (g.inc T) := dite_eq_left rfl
  have hmix (i) (hi : i ≠ v.star) (a) :
      f i a = g.full T (v.z i) a * M i hi := dite_eq_right hi
  let d : Probes v.params T := {
    Row := g.Row T
    Col := g.Col T
    rowNe := g.row_nonempty T
    aspect := ha
    probe := f
    small := by
      simp only [show v.params.star = v.star from rfl, hstar]
      exact fun a r c ↦ g.small_target T ht a r (g.inc T c)
    tiny := by
      intro i hi a
      rw [hmix i hi]
      exact tiny i hi a
    gain := by
      simp only [show v.params.star = v.star from rfl, hstar]
      obtain ⟨e, d, ne, cost, dvd, saved⟩ := g.gain T ht
      exact ⟨e, d, ne, fun r c ↦ cost r (g.inc T c), fun r c ↦ dvd r (g.inc T c), saved⟩
    sim := by
      intro i hi r c
      simp only [show v.params.star = v.star from rfl, hstar, hmix i hi]
      exact ((sim i hi false r c).sub (sim i hi true r c)).symm.dvd
  }
  refine ⟨d, hr, hc, ?_⟩
  refine (g.full_certificate v.z v.star v.label v.at_star T hT).mono ?_
  rintro p ⟨hp, cert⟩
  refine ⟨hp, Probe.cert_columns (Int.castRingHom (ZMod p))
    (S := fun i ↦ g.full T (v.z i)) (S' := f) (target := v.star)
    (g.inc T) (g.inc_inj T) ?_ (fun i hi ↦ ⟨_, hmix i hi⟩) cert⟩
  intro a; rw [hstar, v.at_star]

/-- The one-target obstruction excludes glued data. -/
theorem no_jet_agreement_of_probe_obstruction (h : ProbeObstruction) : NoJetAgreement := by
  classical
  intro g
  obtain ⟨v⟩ := g.labels
  exact h _ _ (gives g v)

end OAI.NumberTheory.EffectiveVojta.Obstruction
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduce)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

variable (P : ProbeParameters)

theorem ec98142_758_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

theorem ec98142_758_1_70 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec98142_758_1_60) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec98142_758_1_60 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

theorem ec98142_758_1_76 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec98142_758_1_75 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98142_758_1_75 P))) (ec98142_758_1_75 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98142_758_1_75 P)

theorem ec98142_758_1_79 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec98142_758_1_74 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec98142_758_1_74 P))) (ec98142_758_1_74 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98142_758_1_74 P)

theorem ec98142_758_1_84 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_78 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_78 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_758_1_78 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_758_1_78 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_78 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_78 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_758_1_78 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_758_1_78 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_78 P) → @LE.le.{0} Real Real.instLE (ec98142_758_1_78 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_78 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_78 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec98142_758_1_85 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_77 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_77 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_758_1_77 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec98142_758_1_77 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_77 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_77 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_758_1_77 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_758_1_77 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_77 P) → @LE.le.{0} Real Real.instLE (ec98142_758_1_77 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_77 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_77 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec98142_758_1_138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec98142_758_1_71 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec98142_758_1_71 P)).1 (ec98142_758_1_2 P).2

theorem ec98142_758_1_178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec98142_758_1_85 P).1 (ec98142_758_1_79 P).1 (ec98142_758_1_138 P)

theorem ec98142_758_1_181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_78 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec98142_758_1_84 P).1 (ec98142_758_1_76 P).1 (ec98142_758_1_138 P)

theorem ec98142_758_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)), And (@LE.le.{0} Real Real.instLE (ec98142_758_1_238 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_89 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec98142_758_1_238 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec98142_758_1_89 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_238 P r) → @LE.le.{0} Real Real.instLE (ec98142_758_1_238 P r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec98142_758_1_89 P) → @LE.le.{0} Real Real.instLE (ec98142_758_1_89 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_238 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_89 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec98142_758_1_238 P r) (ec98142_758_1_89 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_238 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec98142_758_1_89 P)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.ABC.Decoder.Root (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec98142_758_1_238 P r) (ec98142_758_1_89 P)).2.2.2.2.2.2

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


