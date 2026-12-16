-- Prove2me | Definitions.hex_8b.hex_c8.Def_OAIQ844VE149
-- name    : OAIQ844VE149
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:49:39.225213+00:00
-- url     : https://prove2.me/theorems/8bc82a12-e0a2-58a5-ba25-b1503c968c47
-- title:
--   Definitions bundle OAIQ844VE149 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 385 declarations of OpenAI's Lean: 184 definitions and 201 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_27`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_28`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_40`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_48`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_944_1_64`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_511`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_513`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_518`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_521`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_534`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_536`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_538`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_544`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_545`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_547`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_555`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_558`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_571`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_577`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_578`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_580`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_582`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_585`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_591`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_593`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_601`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_612`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_614`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_635`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_643`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_658`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_659`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_660`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_663`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_673`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_674`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_677`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_680`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_3062_1_685` and 144 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_DerivativeIdealDescent`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/DerivativeIdealDescent.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE129`, `OAIQ844VE130` and `OAIQ844VE132` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE171`, `OAIQ844VE172`, `OAIQ844VE176` and `OAIQ844VE192`.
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
import Definitions.hex_2e.hex_84.Def_OAIQ844VE129
import Definitions.hex_43.hex_8a.Def_OAIQ844VE130
import Definitions.hex_d2.hex_21.Def_OAIQ844VE132

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec76064_3062_1_511 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_513 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_518 :
    Nat :=
  ec76064_3062_1_511 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_521 :
    Nat :=
  ec76064_3062_1_513 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_534 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_536 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_3062_1_518

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_538 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_544 :
    Nat :=
  Nat.add ec76064_3062_1_534 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_545 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_547 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_555 :
    Nat :=
  ec76064_3062_1_20 ec76064_3062_1_536

omit [Fintype I] in
theorem ec76064_3062_1_557 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_515 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_515 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_96 d) :=
  fun (m : Nat) ↦ ec76064_3062_1_146 (ec76064_3062_1_515 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_558 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_138

omit [Fintype I] in
theorem ec76064_3062_1_560 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_515 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_515 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_96 d) :=
  fun (m : Nat) ↦ ec76064_3062_1_161 (ec76064_3062_1_515 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_565 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_571 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_544

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_577 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_218

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_578 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_218

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_580 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_3062_1_578

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_582 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_254

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_585 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_254

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_591 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_301

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_593 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_301

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_601 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_334

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_612 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_3062_1_591

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_614 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_334

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_635 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_346

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_643 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_346

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_658 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_369

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_659 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_369

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_660 :
    Nat :=
  Nat.mul (nat_lit 20) ec76064_3062_1_643

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_663 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_3062_1_635

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_673 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_394

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_674 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_394

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_677 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_680 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_685 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_423

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_687 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_423

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_692 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_430

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_693 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_430

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_695 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_451

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_700 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_451

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_702 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_467

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_705 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_467

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_707 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_475

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_709 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_475

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_711 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_485

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_712 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_485

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_717 :
    Nat :=
  ec76064_3062_1_511 ec76064_3062_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_719 :
    Nat :=
  ec76064_3062_1_513 ec76064_3062_1_502

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_721 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_3062_1_712

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_742 :
    Nat :=
  Nat.add ec76064_3062_1_521 ec76064_3062_1_577

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_748 :
    Nat :=
  ec76064_3062_1_20 ec76064_3062_1_742

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_750 :
    Nat :=
  Nat.add ec76064_3062_1_582 ec76064_3062_1_545

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_752 :
    Nat :=
  ec76064_3062_1_55 ec76064_3062_1_750

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_760 :
    Nat :=
  Nat.add ec76064_3062_1_601 ec76064_3062_1_565

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_761 :
    Nat :=
  Nat.add ec76064_3062_1_547 ec76064_3062_1_635

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_762 :
    Nat :=
  Nat.add ec76064_3062_1_659 ec76064_3062_1_538

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_768 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_760

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_769 :
    Nat :=
  ec76064_3062_1_55 ec76064_3062_1_761

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_770 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_762

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_772 :
    Nat :=
  Nat.add ec76064_3062_1_580 ec76064_3062_1_612

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_783 :
    Nat :=
  Nat.add ec76064_3062_1_660 ec76064_3062_1_614

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_789 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_783

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_796 :
    Nat :=
  Nat.add ec76064_3062_1_578 ec76064_3062_1_711

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_797 :
    Nat :=
  Nat.add ec76064_3062_1_673 ec76064_3062_1_680

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_798 :
    Nat :=
  ec76064_3062_1_11 ec76064_3062_1_796

omit [Fintype I] in
theorem ec76064_3062_1_799 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_96 d) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_146 (ec76064_3062_1_792 m K)

omit [Fintype I] in
theorem ec76064_3062_1_801 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_96 d) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_161 (ec76064_3062_1_792 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_803 :
    Nat :=
  Nat.add ec76064_3062_1_721 ec76064_3062_1_593

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_805 :
    Nat :=
  Nat.add ec76064_3062_1_707 ec76064_3062_1_663

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_807 :
    Nat :=
  Nat.add ec76064_3062_1_685 ec76064_3062_1_692

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_808 :
    Nat :=
  Nat.add ec76064_3062_1_695 ec76064_3062_1_677

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_810 :
    Nat :=
  ec76064_3062_1_11 ec76064_3062_1_805

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_811 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_808

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_815 :
    Nat :=
  Nat.add ec76064_3062_1_702 ec76064_3062_1_695

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_816 :
    Nat :=
  Nat.add ec76064_3062_1_719 ec76064_3062_1_687

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_817 :
    Nat :=
  Nat.add ec76064_3062_1_709 ec76064_3062_1_700

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_818 :
    Nat :=
  Nat.add ec76064_3062_1_711 ec76064_3062_1_693

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_820 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_816

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_822 :
    Nat :=
  ec76064_3062_1_11 ec76064_3062_1_817

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_823 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_818

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_824 :
    Nat :=
  Nat.add ec76064_3062_1_705 ec76064_3062_1_711

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_846 :
    Nat :=
  Nat.add ec76064_3062_1_803 ec76064_3062_1_585

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_849 :
    Nat :=
  Nat.add ec76064_3062_1_797 ec76064_3062_1_658

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_850 :
    Nat :=
  ec76064_3062_1_55 ec76064_3062_1_846

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_851 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_849

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_853 :
    Nat :=
  Nat.add ec76064_3062_1_558 ec76064_3062_1_824

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_854 :
    Nat :=
  Nat.add ec76064_3062_1_807 ec76064_3062_1_674

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_856 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_854

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_857 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_853

omit [Fintype I] in
theorem ec76064_3062_1_865 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_859 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_859 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_96 d) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_146 (ec76064_3062_1_859 m K)

omit [Fintype I] in
theorem ec76064_3062_1_868 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_859 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_859 m K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_96 d) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_161 (ec76064_3062_1_859 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_869 :
    Nat :=
  Nat.add ec76064_3062_1_748 ec76064_3062_1_789

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_870 :
    Nat :=
  Nat.add ec76064_3062_1_772 ec76064_3062_1_769

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_872 :
    Nat :=
  Nat.add ec76064_3062_1_815 ec76064_3062_1_717

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_873 :
    Nat :=
  ec76064_3062_1_59 ec76064_3062_1_872

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_879 :
    Nat :=
  Nat.add ec76064_3062_1_851 ec76064_3062_1_555

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_882 :
    Nat :=
  Nat.add ec76064_3062_1_820 ec76064_3062_1_752

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_885 :
    Nat :=
  Nat.add ec76064_3062_1_571 ec76064_3062_1_869

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_887 :
    Nat :=
  Nat.add ec76064_3062_1_810 ec76064_3062_1_798

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_888 :
    Nat :=
  Nat.add ec76064_3062_1_811 ec76064_3062_1_822

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_889 :
    Nat :=
  Nat.add ec76064_3062_1_856 ec76064_3062_1_770

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_895 :
    Nat :=
  Nat.add ec76064_3062_1_768 ec76064_3062_1_873

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_901 :
    Nat :=
  Nat.add ec76064_3062_1_850 ec76064_3062_1_870

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_902 :
    Nat :=
  Nat.add ec76064_3062_1_823 ec76064_3062_1_887

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_905 :
    Nat :=
  Nat.add ec76064_3062_1_879 ec76064_3062_1_885

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_906 :
    Nat :=
  Nat.add ec76064_3062_1_857 ec76064_3062_1_889

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_918 :
    Nat :=
  Nat.add ec76064_3062_1_882 ec76064_3062_1_901

omit [Fintype I] in
theorem ec76064_3062_1_923 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_484 d) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14224) ec76064_3062_1_484 (ec76064_3062_1_919 m K)

omit [Fintype I] in
theorem ec76064_3062_1_926 :
    ∀ (m : Nat) (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_3062_1_921 m K)

omit [Fintype I] in
theorem ec76064_3062_1_927 :
    ∀ (m : Nat) (K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_3062_1_921 m K)

omit [Fintype I] in
theorem ec76064_3062_1_928 :
    ∀ (m : Nat) (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_3062_1_921 m K)

omit [Fintype I] in
theorem ec76064_3062_1_930 :
    ∀ (m : Nat) (K x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_3062_1_921 m K)

omit [Fintype I] in
theorem ec76064_3062_1_931 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add k l) Bool.false :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_3062_1_921 m K)

omit [Fintype I] in
theorem ec76064_3062_1_932 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_3062_1_921 m K)

omit [Fintype I] in
theorem ec76064_3062_1_933 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add k l) Bool.false :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_3062_1_921 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_934 :
    Nat :=
  Nat.add ec76064_3062_1_888 ec76064_3062_1_902

omit [Fintype I] in
theorem ec76064_3062_1_935 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_921 m K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add k l) Bool.false :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_3062_1_921 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_944 :
    Nat :=
  Nat.add ec76064_3062_1_895 ec76064_3062_1_906

omit [Fintype I] in
theorem ec76064_3062_1_947 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 d) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)

omit [Fintype I] in
theorem ec76064_3062_1_948 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 d) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)

omit [Fintype I] in
theorem ec76064_3062_1_949 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18576) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18576) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18576) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) d t :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)

omit [Fintype I] in
theorem ec76064_3062_1_951 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_507 (ec76064_3062_1_946 m K) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)

omit [Fintype I] in
theorem ec76064_3062_1_952 :
    ∀ (m : Nat) (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_3062_1_950 m K)

omit [Fintype I] in
theorem ec76064_3062_1_953 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add k l) Bool.false :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_3062_1_950 m K)

omit [Fintype I] in
theorem ec76064_3062_1_954 :
    ∀ (m : Nat) (K x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_3062_1_950 m K)

omit [Fintype I] in
theorem ec76064_3062_1_955 :
    ∀ (m : Nat) (K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_3062_1_950 m K)

omit [Fintype I] in
theorem ec76064_3062_1_956 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add k l) Bool.false :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_3062_1_950 m K)

omit [Fintype I] in
theorem ec76064_3062_1_957 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add k l) Bool.false :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_3062_1_950 m K)

omit [Fintype I] in
theorem ec76064_3062_1_958 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_3062_1_950 m K)

omit [Fintype I] in
theorem ec76064_3062_1_959 :
    ∀ (m : Nat) (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add k l) Bool.true :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_3062_1_950 m K)

omit [Fintype I] in
theorem ec76064_3062_1_960 :
    ∀ (m : Nat) (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_3062_1_950 m K)

omit [Fintype I] in
theorem ec76064_3062_1_961 :
    ∀ (m : Nat) (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ n) k) s :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_3062_1_950 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_969 :
    Nat :=
  Nat.add ec76064_3062_1_905 ec76064_3062_1_934

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_973 :
    Nat :=
  Nat.add ec76064_3062_1_918 ec76064_3062_1_944

omit [Fintype I] in
theorem ec76064_3062_1_976 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_502 (ec76064_3062_1_943 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_502 (ec76064_3062_1_470 m K) (ec76064_3062_1_943 m K) (ec76064_3062_1_951 m K)

omit [Fintype I] in
theorem ec76064_3062_1_983 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) ec76064_3062_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_485) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_485 ec76064_3062_1_81 (ec76064_3062_1_941 m K) (ec76064_3062_1_976 m K)

omit [Fintype I] in
theorem ec76064_3062_1_984 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_485 (ec76064_3062_1_941 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_485 ec76064_3062_1_81 (ec76064_3062_1_941 m K) (ec76064_3062_1_976 m K)

omit [Fintype I] in
theorem ec76064_3062_1_988 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_475 (ec76064_3062_1_937 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_475 (ec76064_3062_1_381 K) (ec76064_3062_1_937 m K) (ec76064_3062_1_984 m K)

omit [Fintype I] in
theorem ec76064_3062_1_990 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_467 (ec76064_3062_1_920 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_467 (ec76064_3062_1_69 m) (ec76064_3062_1_920 m K) (ec76064_3062_1_988 m K)

omit [Fintype I] in
theorem ec76064_3062_1_993 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_451 (ec76064_3062_1_915 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_451 (ec76064_3062_1_404 K) (ec76064_3062_1_915 m K) (ec76064_3062_1_990 m K)

omit [Fintype I] in
theorem ec76064_3062_1_994 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_404 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_451) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_451 (ec76064_3062_1_404 K) (ec76064_3062_1_915 m K) (ec76064_3062_1_990 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1000 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (ec76064_3062_1_495 K) ec76064_3062_1_677 → @Eq.{1} Real (ec76064_3062_1_495 K) (ec76064_3062_1_404 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_695 ec76064_3062_1_677) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K (ec76064_3062_1_404 K) (ec76064_3062_1_495 K) ec76064_3062_1_695 ec76064_3062_1_677 (ec76064_3062_1_994 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1003 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_430 (ec76064_3062_1_913 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_430 ec76064_3062_1_78 (ec76064_3062_1_913 m K) (ec76064_3062_1_993 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1004 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_430) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_430 ec76064_3062_1_78 (ec76064_3062_1_913 m K) (ec76064_3062_1_993 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1005 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) ec76064_3062_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_430) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_430 ec76064_3062_1_78 (ec76064_3062_1_913 m K) (ec76064_3062_1_993 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1020 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (ec76064_3062_1_542 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_423) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_423 (ec76064_3062_1_542 m K) (ec76064_3062_1_907 m K) (ec76064_3062_1_1003 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1021 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_542 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_423) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_423 (ec76064_3062_1_542 m K) (ec76064_3062_1_907 m K) (ec76064_3062_1_1003 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1022 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_423 (ec76064_3062_1_907 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_423 (ec76064_3062_1_542 m K) (ec76064_3062_1_907 m K) (ec76064_3062_1_1003 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1030 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_69 m) ec76064_3062_1_81) (Nat.add ec76064_3062_1_705 ec76064_3062_1_711) :=
  fun (m : Nat) (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_3062_1_950 m K) (ec76064_3062_1_69 m) ec76064_3062_1_81 ec76064_3062_1_705 ec76064_3062_1_711 (ec76064_3062_1_947 m K ec76064_3062_1_467 (ec76064_3062_1_69 m) (ec76064_3062_1_920 m K) (ec76064_3062_1_988 m K)) (ec76064_3062_1_983 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1032 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_78) ec76064_3062_1_692 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_542 m K) ec76064_3062_1_78)) (Nat.add ec76064_3062_1_685 ec76064_3062_1_692) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_958 m K (ec76064_3062_1_542 m K) ec76064_3062_1_78 ec76064_3062_1_685 ec76064_3062_1_692 (ec76064_3062_1_1021 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1034 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (ec76064_3062_1_495 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_409) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_409 (ec76064_3062_1_495 K) (ec76064_3062_1_904 m K) (ec76064_3062_1_1022 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1035 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_409 (ec76064_3062_1_904 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_409 (ec76064_3062_1_495 K) (ec76064_3062_1_904 m K) (ec76064_3062_1_1022 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1036 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_495 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_409) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_409 (ec76064_3062_1_495 K) (ec76064_3062_1_904 m K) (ec76064_3062_1_1022 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1046 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_710 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_394) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_394 (ec76064_3062_1_710 m K) (ec76064_3062_1_897 m K) (ec76064_3062_1_1035 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1047 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (ec76064_3062_1_710 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_394) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_394 (ec76064_3062_1_710 m K) (ec76064_3062_1_897 m K) (ec76064_3062_1_1035 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1048 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_394 (ec76064_3062_1_897 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_394 (ec76064_3062_1_710 m K) (ec76064_3062_1_897 m K) (ec76064_3062_1_1035 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1060 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_542 m K) (ec76064_3062_1_470 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_719 ec76064_3062_1_687) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K (ec76064_3062_1_470 m K) (ec76064_3062_1_542 m K) ec76064_3062_1_719 ec76064_3062_1_687 (ec76064_3062_1_948 m K ec76064_3062_1_502 (ec76064_3062_1_470 m K) (ec76064_3062_1_943 m K) (ec76064_3062_1_951 m K)) (ec76064_3062_1_1020 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1067 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_495 K)) ec76064_3062_1_680 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_710 m K) (ec76064_3062_1_495 K))) (Nat.add ec76064_3062_1_673 ec76064_3062_1_680) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_958 m K (ec76064_3062_1_710 m K) (ec76064_3062_1_495 K) ec76064_3062_1_673 ec76064_3062_1_680 (ec76064_3062_1_1046 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1070 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (ec76064_3062_1_780 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_369) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_369 (ec76064_3062_1_780 m K) (ec76064_3062_1_871 m K) (ec76064_3062_1_1048 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1071 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_369 (ec76064_3062_1_871 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_369 (ec76064_3062_1_780 m K) (ec76064_3062_1_871 m K) (ec76064_3062_1_1048 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1072 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_780 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_369) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_369 (ec76064_3062_1_780 m K) (ec76064_3062_1_871 m K) (ec76064_3062_1_1048 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1084 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_78 ec76064_3062_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_711 ec76064_3062_1_693) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K ec76064_3062_1_107 ec76064_3062_1_78 ec76064_3062_1_711 ec76064_3062_1_693 (ec76064_3062_1_954 m K ec76064_3062_1_81 ec76064_3062_1_711 (ec76064_3062_1_983 m K)) (ec76064_3062_1_1005 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1085 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_711 ec76064_3062_1_693) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1084 m K ec76064_3062_1_36

omit [Fintype I] in
theorem ec76064_3062_1_1086 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_719 ec76064_3062_1_687) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1060 m K (ec76064_3062_1_966 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1087 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_404 K) (ec76064_3062_1_399 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_709 ec76064_3062_1_700) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K (ec76064_3062_1_399 K) (ec76064_3062_1_404 K) ec76064_3062_1_709 ec76064_3062_1_700 (ec76064_3062_1_954 m K (ec76064_3062_1_381 K) ec76064_3062_1_709 (ec76064_3062_1_947 m K ec76064_3062_1_475 (ec76064_3062_1_381 K) (ec76064_3062_1_937 m K) (ec76064_3062_1_984 m K))) (ec76064_3062_1_947 m K ec76064_3062_1_451 (ec76064_3062_1_404 K) (ec76064_3062_1_915 m K) (ec76064_3062_1_990 m K))

omit [Fintype I] in
theorem ec76064_3062_1_1088 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (ec76064_3062_1_40 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_346) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_346 (ec76064_3062_1_40 K) (ec76064_3062_1_855 m K) (ec76064_3062_1_1071 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1089 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_40 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_346) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_346 (ec76064_3062_1_40 K) (ec76064_3062_1_855 m K) (ec76064_3062_1_1071 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1090 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_346 (ec76064_3062_1_855 m K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_346 (ec76064_3062_1_40 K) (ec76064_3062_1_855 m K) (ec76064_3062_1_1071 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1091 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) ec76064_3062_1_182 ec76064_3062_1_538 → @LT.lt.{0} Real Real.instLT (ec76064_3062_1_780 m K) ec76064_3062_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_659 ec76064_3062_1_538) Bool.true :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_959 m K (ec76064_3062_1_780 m K) ec76064_3062_1_182 ec76064_3062_1_659 ec76064_3062_1_538 (ec76064_3062_1_1072 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1092 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_709 ec76064_3062_1_700) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1087 m K (ec76064_3062_1_387 K)

omit [Fintype I] in
theorem ec76064_3062_1_1100 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_69 m) (ec76064_3062_1_404 K))) (Nat.add ec76064_3062_1_702 ec76064_3062_1_695) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_958 m K (ec76064_3062_1_69 m) (ec76064_3062_1_404 K) ec76064_3062_1_702 ec76064_3062_1_695 (ec76064_3062_1_948 m K ec76064_3062_1_467 (ec76064_3062_1_69 m) (ec76064_3062_1_920 m K) (ec76064_3062_1_988 m K)) (ec76064_3062_1_994 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1102 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_818) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_818 Bool.false (nat_lit 63) (ec76064_3062_1_1085 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1103 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_816) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_816 Bool.false (nat_lit 63) (ec76064_3062_1_1086 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1104 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec76064_3062_1_40 K))) (Nat.mul (nat_lit 20) ec76064_3062_1_643) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_960 m K (ec76064_3062_1_40 K) ec76064_3062_1_643 (nat_lit 20) (ec76064_3062_1_1089 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1105 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec76064_3062_1_40 K)) (Nat.mul (nat_lit 8) ec76064_3062_1_635) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_952 m K (ec76064_3062_1_40 K) ec76064_3062_1_635 (nat_lit 8) (ec76064_3062_1_1088 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1108 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_3062_1_817) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_817 Bool.false (nat_lit 127) (ec76064_3062_1_1092 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1110 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (ec76064_3062_1_379 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_334) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_334 (ec76064_3062_1_379 K) (ec76064_3062_1_834 m) (ec76064_3062_1_1090 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1111 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_334 (ec76064_3062_1_834 m) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_334 (ec76064_3062_1_379 K) (ec76064_3062_1_834 m) (ec76064_3062_1_1090 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1112 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_379 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_334) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_334 (ec76064_3062_1_379 K) (ec76064_3062_1_834 m) (ec76064_3062_1_1090 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1116 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (ec76064_3062_1_470 m K) ec76064_3062_1_717 → @Eq.{1} Real (ec76064_3062_1_470 m K) (ec76064_3062_1_449 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_815 ec76064_3062_1_717) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K (ec76064_3062_1_449 m K) (ec76064_3062_1_470 m K) ec76064_3062_1_815 ec76064_3062_1_717 (ec76064_3062_1_1100 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1117 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (ec76064_3062_1_379 K) ec76064_3062_1_614 → @Eq.{1} Real (ec76064_3062_1_379 K) (ec76064_3062_1_117 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_660 ec76064_3062_1_614) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K (ec76064_3062_1_117 K) (ec76064_3062_1_379 K) ec76064_3062_1_660 ec76064_3062_1_614 (ec76064_3062_1_1104 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1118 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_752 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_820 ec76064_3062_1_752) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_820 ec76064_3062_1_752 Bool.false Bool.false (ec76064_3062_1_1103 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1119 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (ec76064_3062_1_456 m) ec76064_3062_1_565 → @LE.le.{0} Real Real.instLE (ec76064_3062_1_379 K) (ec76064_3062_1_456 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_601 ec76064_3062_1_565) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_957 m K (ec76064_3062_1_379 K) (ec76064_3062_1_456 m) ec76064_3062_1_601 ec76064_3062_1_565 (ec76064_3062_1_1112 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1120 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_301 (ec76064_3062_1_813 m) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_301 ec76064_3062_1_75 (ec76064_3062_1_813 m) (ec76064_3062_1_1111 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1121 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) ec76064_3062_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_301) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_301 ec76064_3062_1_75 (ec76064_3062_1_813 m) (ec76064_3062_1_1111 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1122 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_301) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_301 ec76064_3062_1_75 (ec76064_3062_1_813 m) (ec76064_3062_1_1111 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1123 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_887 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_823 ec76064_3062_1_887) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_823 ec76064_3062_1_887 Bool.false Bool.false (ec76064_3062_1_1102 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1125 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_3062_1_75) (Nat.mul (nat_lit 256) ec76064_3062_1_591) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_952 m K ec76064_3062_1_75 ec76064_3062_1_591 (nat_lit 256) (ec76064_3062_1_1121 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1126 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_74) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_254) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_254 ec76064_3062_1_74 (ec76064_3062_1_793 m) (ec76064_3062_1_1120 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1127 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) ec76064_3062_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_254) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_254 ec76064_3062_1_74 (ec76064_3062_1_793 m) (ec76064_3062_1_1120 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1128 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_254 (ec76064_3062_1_793 m) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_254 ec76064_3062_1_74 (ec76064_3062_1_793 m) (ec76064_3062_1_1120 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1131 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_218 (ec76064_3062_1_744 m) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_218 ec76064_3062_1_393 (ec76064_3062_1_744 m) (ec76064_3062_1_1128 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1132 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) ec76064_3062_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_218) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_218 ec76064_3062_1_393 (ec76064_3062_1_744 m) (ec76064_3062_1_1128 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1133 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_393) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_218) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_218 ec76064_3062_1_393 (ec76064_3062_1_744 m) (ec76064_3062_1_1128 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1134 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) ec76064_3062_1_389 ec76064_3062_1_545 → @Eq.{1} Real ec76064_3062_1_389 ec76064_3062_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_582 ec76064_3062_1_545) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K ec76064_3062_1_74 ec76064_3062_1_389 ec76064_3062_1_582 ec76064_3062_1_545 (ec76064_3062_1_1126 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1135 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_470 m K) (ec76064_3062_1_449 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_815 ec76064_3062_1_717) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1116 m K (ec76064_3062_1_947 m K ec76064_3062_1_502 (ec76064_3062_1_470 m K) (ec76064_3062_1_943 m K) (ec76064_3062_1_951 m K))

omit [Fintype I] in
theorem ec76064_3062_1_1139 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_3062_1_393)) (Nat.mul (nat_lit 594) ec76064_3062_1_578) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_960 m K ec76064_3062_1_393 ec76064_3062_1_578 (nat_lit 594) (ec76064_3062_1_1133 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1140 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (ec76064_3062_1_456 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_138) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_138 (ec76064_3062_1_456 m) ec76064_3062_1_587 (ec76064_3062_1_1131 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1141 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_3062_1_456 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_138) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_138 (ec76064_3062_1_456 m) ec76064_3062_1_587 (ec76064_3062_1_1131 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1142 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_138 ec76064_3062_1_587 :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_138 (ec76064_3062_1_456 m) ec76064_3062_1_587 (ec76064_3062_1_1131 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1143 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) ec76064_3062_1_81 ec76064_3062_1_711 → @Eq.{1} Real ec76064_3062_1_81 ec76064_3062_1_393 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_578 ec76064_3062_1_711) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K ec76064_3062_1_393 ec76064_3062_1_81 ec76064_3062_1_578 ec76064_3062_1_711 (ec76064_3062_1_1133 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1145 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_389) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_111) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_111 ec76064_3062_1_389 ec76064_3062_1_413 (ec76064_3062_1_1142 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1146 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) ec76064_3062_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_111) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_111 ec76064_3062_1_389 ec76064_3062_1_413 (ec76064_3062_1_1142 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1147 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_111 ec76064_3062_1_413 :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_111 ec76064_3062_1_389 ec76064_3062_1_413 (ec76064_3062_1_1142 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1148 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) ec76064_3062_1_135 ec76064_3062_1_612 → @LE.le.{0} Real Real.instLE ec76064_3062_1_411 ec76064_3062_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_580 ec76064_3062_1_612) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_957 m K ec76064_3062_1_411 ec76064_3062_1_135 ec76064_3062_1_580 ec76064_3062_1_612 (ec76064_3062_1_1139 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1149 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (ec76064_3062_1_213 m) ec76064_3062_1_824 → @Eq.{1} Real (ec76064_3062_1_456 m) (ec76064_3062_1_213 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_558 ec76064_3062_1_824) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_953 m K (ec76064_3062_1_456 m) (ec76064_3062_1_213 m) ec76064_3062_1_558 ec76064_3062_1_824 (ec76064_3062_1_1141 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1150 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_495 K) (ec76064_3062_1_404 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_695 ec76064_3062_1_677) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1000 m K (ec76064_3062_1_1034 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1151 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_542 m K) ec76064_3062_1_78)) (Nat.add ec76064_3062_1_685 ec76064_3062_1_692) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1032 m K (ec76064_3062_1_1004 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1152 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_695 ec76064_3062_1_677) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1150 m K (ec76064_3062_1_826 K)

omit [Fintype I] in
theorem ec76064_3062_1_1153 :
    ∀ (m : Nat) (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K) ec76064_3062_1_51 ec76064_3062_1_235 :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_949 m K ec76064_3062_1_51 ec76064_3062_1_182 ec76064_3062_1_235 (ec76064_3062_1_1147 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1154 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) ec76064_3062_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 ec76064_3062_1_51) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K ec76064_3062_1_51 ec76064_3062_1_182 ec76064_3062_1_235 (ec76064_3062_1_1147 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1155 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 ec76064_3062_1_51) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K ec76064_3062_1_51 ec76064_3062_1_182 ec76064_3062_1_235 (ec76064_3062_1_1147 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1159 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (ec76064_3062_1_40 K) ec76064_3062_1_635 → @LE.le.{0} Real Real.instLE ec76064_3062_1_389 (ec76064_3062_1_40 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_547 ec76064_3062_1_635) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_957 m K ec76064_3062_1_389 (ec76064_3062_1_40 K) ec76064_3062_1_547 ec76064_3062_1_635 (ec76064_3062_1_1145 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1166 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_808) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_808 Bool.false (nat_lit 63) (ec76064_3062_1_1152 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1167 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (ec76064_3062_1_710 m K) ec76064_3062_1_674 → @Eq.{1} Real (ec76064_3062_1_710 m K) (ec76064_3062_1_576 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_807 ec76064_3062_1_674) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K (ec76064_3062_1_576 m K) (ec76064_3062_1_710 m K) ec76064_3062_1_807 ec76064_3062_1_674 (ec76064_3062_1_1151 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1169 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_3062_1_123) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_507 (nat_lit 1)) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_948 m K (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18576)) (ec76064_3062_1_1153 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1170 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18576) ec76064_3062_1_507 (ec76064_3062_1_946 m K)) ec76064_3062_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_507 (nat_lit 1)) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_947 m K (nat_lit 1) ec76064_3062_1_123 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18576)) (ec76064_3062_1_1153 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1171 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_381 K) (ec76064_3062_1_100 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_707 ec76064_3062_1_663) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_953 m K (ec76064_3062_1_381 K) (ec76064_3062_1_100 K) ec76064_3062_1_707 ec76064_3062_1_663 (ec76064_3062_1_948 m K ec76064_3062_1_475 (ec76064_3062_1_381 K) (ec76064_3062_1_937 m K) (ec76064_3062_1_984 m K)) (ec76064_3062_1_1105 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1172 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (nat_lit 0) → @Eq.{1} Real ec76064_3062_1_182 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_534 (nat_lit 0)) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_953 m K ec76064_3062_1_182 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_534 (nat_lit 0) (ec76064_3062_1_1155 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1173 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_707 ec76064_3062_1_663) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1171 m K (ec76064_3062_1_290 K)

omit [Fintype I] in
theorem ec76064_3062_1_1177 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_3062_1_134 ec76064_3062_1_75)) (Nat.add ec76064_3062_1_721 ec76064_3062_1_593) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_958 m K ec76064_3062_1_134 ec76064_3062_1_75 ec76064_3062_1_721 ec76064_3062_1_593 (ec76064_3062_1_960 m K ec76064_3062_1_81 ec76064_3062_1_712 (nat_lit 1) (ec76064_3062_1_948 m K ec76064_3062_1_485 ec76064_3062_1_81 (ec76064_3062_1_941 m K) (ec76064_3062_1_976 m K))) (ec76064_3062_1_1122 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1180 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_811 ec76064_3062_1_822) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_811 ec76064_3062_1_822 Bool.false Bool.false (ec76064_3062_1_1166 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1181 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_182 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_534 (nat_lit 0)) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1172 m K (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_3062_1_950 m K))

omit [Fintype I] in
theorem ec76064_3062_1_1182 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_534 (nat_lit 0)) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1181 m K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit [Fintype I] in
theorem ec76064_3062_1_1183 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) ec76064_3062_1_393 ec76064_3062_1_577 → @Eq.{1} Real ec76064_3062_1_393 ec76064_3062_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_521 ec76064_3062_1_577) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K ec76064_3062_1_123 ec76064_3062_1_393 ec76064_3062_1_521 ec76064_3062_1_577 (ec76064_3062_1_1169 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1184 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_3062_1_805) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_805 Bool.false (nat_lit 127) (ec76064_3062_1_1173 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1190 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_81 ec76064_3062_1_393 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_578 ec76064_3062_1_711) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1143 m K (ec76064_3062_1_983 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1191 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_578 ec76064_3062_1_711) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1190 m K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] in
theorem ec76064_3062_1_1192 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) ec76064_3062_1_74 ec76064_3062_1_585 → @Eq.{1} Real ec76064_3062_1_74 ec76064_3062_1_248 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_803 ec76064_3062_1_585) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K ec76064_3062_1_248 ec76064_3062_1_74 ec76064_3062_1_803 ec76064_3062_1_585 (ec76064_3062_1_1177 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1193 :
    ∀ (m : Nat) (K : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add (nat_lit 0) ec76064_3062_1_518) Bool.true :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_959 m K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_3062_1_123 (nat_lit 0) ec76064_3062_1_518 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_3062_1_950 m K)) (ec76064_3062_1_1170 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1194 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add (nat_lit 0) ec76064_3062_1_518) Bool.true :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1193 m K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec76064_3062_1_1196 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_544) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_544 Bool.false (nat_lit 63) (ec76064_3062_1_1182 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1199 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_798 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_810 ec76064_3062_1_798) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_810 ec76064_3062_1_798 Bool.false Bool.false (ec76064_3062_1_1184 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1201 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_3062_1_796) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_796 Bool.false (nat_lit 127) (ec76064_3062_1_1191 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1204 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 721)) ec76064_3062_1_536) Bool.true :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_536 Bool.true (nat_lit 721) (ec76064_3062_1_1194 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1206 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_869 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_571 ec76064_3062_1_869) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_571 ec76064_3062_1_869 Bool.false Bool.false (ec76064_3062_1_1196 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1208 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_710 m K) (ec76064_3062_1_495 K))) (Nat.add ec76064_3062_1_673 ec76064_3062_1_680) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1067 m K (ec76064_3062_1_1036 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1213 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_3062_1_950 m K) (ec76064_3062_1_780 m K) ec76064_3062_1_658 → @Eq.{1} Real (ec76064_3062_1_780 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_710 m K) (ec76064_3062_1_495 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_797 ec76064_3062_1_658) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_956 m K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_710 m K) (ec76064_3062_1_495 K)) (ec76064_3062_1_780 m K) ec76064_3062_1_797 ec76064_3062_1_658 (ec76064_3062_1_1208 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1227 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_456 m) (ec76064_3062_1_213 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_558 ec76064_3062_1_824) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1149 m K (ec76064_3062_1_1030 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1230 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_379 K) (ec76064_3062_1_117 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_660 ec76064_3062_1_614) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1117 m K (ec76064_3062_1_1110 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1231 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_660 ec76064_3062_1_614) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1230 m K (ec76064_3062_1_291 K)

omit [Fintype I] in
theorem ec76064_3062_1_1232 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 63)) ec76064_3062_1_783) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_783 Bool.false (nat_lit 63) (ec76064_3062_1_1231 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1235 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_710 m K) (ec76064_3062_1_576 m K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_807 ec76064_3062_1_674) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1167 m K (ec76064_3062_1_1047 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1240 :
    ∀ (m : Nat) (K : Real), @LT.lt.{0} Real Real.instLT (ec76064_3062_1_780 m K) ec76064_3062_1_182 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_659 ec76064_3062_1_538) Bool.true :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1091 m K (ec76064_3062_1_1154 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1241 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE ec76064_3062_1_389 (ec76064_3062_1_40 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_547 ec76064_3062_1_635) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1159 m K (ec76064_3062_1_1088 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1243 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE (ec76064_3062_1_379 K) (ec76064_3062_1_456 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_601 ec76064_3062_1_565) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1119 m K (ec76064_3062_1_1140 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1250 :
    ∀ (m : Nat) (K : Real), @LE.le.{0} Real Real.instLE ec76064_3062_1_411 ec76064_3062_1_135 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_580 ec76064_3062_1_612) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1148 m K (ec76064_3062_1_1125 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1251 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_580 ec76064_3062_1_612) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1250 m K ec76064_3062_1_289

omit [Fintype I] in
theorem ec76064_3062_1_1255 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_811 ec76064_3062_1_822) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1180 m K (ec76064_3062_1_1108 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1256 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_389 ec76064_3062_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_582 ec76064_3062_1_545) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1134 m K (ec76064_3062_1_1146 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1257 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_582 ec76064_3062_1_545) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1256 m K ec76064_3062_1_429

omit [Fintype I] in
theorem ec76064_3062_1_1258 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_769 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_772 ec76064_3062_1_769) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_772 ec76064_3062_1_769 Bool.false Bool.false (ec76064_3062_1_1251 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1261 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_3062_1_750) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_750 Bool.false (nat_lit 255) (ec76064_3062_1_1257 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1262 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_902 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_888 ec76064_3062_1_902) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_888 ec76064_3062_1_902 Bool.false Bool.false (ec76064_3062_1_1255 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1264 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_780 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_3062_1_710 m K) (ec76064_3062_1_495 K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_797 ec76064_3062_1_658) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1213 m K (ec76064_3062_1_1070 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1265 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_74 ec76064_3062_1_248 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_803 ec76064_3062_1_585) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1192 m K (ec76064_3062_1_1127 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1266 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_803 ec76064_3062_1_585) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1265 m K ec76064_3062_1_287

omit [Fintype I] in
theorem ec76064_3062_1_1267 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_393 ec76064_3062_1_123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_521 ec76064_3062_1_577) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1183 m K (ec76064_3062_1_1132 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1268 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_521 ec76064_3062_1_577) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1267 m K ec76064_3062_1_471

omit [Fintype I] in
theorem ec76064_3062_1_1269 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_3062_1_846) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_846 Bool.false (nat_lit 255) (ec76064_3062_1_1266 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1270 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.mul (Nat.succ (nat_lit 721)) ec76064_3062_1_742) Bool.false :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_961 m K ec76064_3062_1_742 Bool.false (nat_lit 721) (ec76064_3062_1_1268 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1271 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_870 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_850 ec76064_3062_1_870) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_850 ec76064_3062_1_870 Bool.false Bool.false (ec76064_3062_1_1269 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1272 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_789 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_748 ec76064_3062_1_789) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_748 ec76064_3062_1_789 Bool.false Bool.false (ec76064_3062_1_1270 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1276 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_810 ec76064_3062_1_798) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1199 m K (ec76064_3062_1_1201 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1284 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_820 ec76064_3062_1_752) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1118 m K (ec76064_3062_1_1261 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1285 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) ec76064_3062_1_901 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_882 ec76064_3062_1_901) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_955 m K ec76064_3062_1_882 ec76064_3062_1_901 Bool.false Bool.false (ec76064_3062_1_1284 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1291 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_823 ec76064_3062_1_887) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1123 m K (ec76064_3062_1_1276 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1293 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_748 ec76064_3062_1_789) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1272 m K (ec76064_3062_1_1232 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1298 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_571 ec76064_3062_1_869) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1206 m K (ec76064_3062_1_1293 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1299 :
    ∀ (m : Nat) (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_950 m K) (Nat.add ec76064_3062_1_888 ec76064_3062_1_902) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1262 m K (ec76064_3062_1_1291 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1313 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_3062_1_96 d) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_801 m K

omit [Fintype I] in
theorem ec76064_3062_1_1315 :
    ∀ (m : Nat) (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_3062_1_96 (ec76064_3062_1_792 m K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_3062_1_96 d) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_799 m K

omit [Fintype I] in
theorem ec76064_3062_1_1318 :
    ∀ (m : Nat) (K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_3062_1_921 m K) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_927 m K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_60

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_86 :
    Nat :=
  ec76064_4235_1_65 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_103 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_4235_1_86

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_194 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_192

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_195 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_192

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_202 :
    Nat :=
  ec76064_4235_1_195 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_204 :
    Nat :=
  ec76064_4235_1_194 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_211 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_212 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_215 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_4235_1_204

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_222 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_223 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_4235_1_212

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_225 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_226 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_4235_1_211

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_227 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec76064_4235_1_211

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_230 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_231 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_4235_1_222

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_236 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_238 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_4235_1_225

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_239 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 78117738)) ec76064_4235_1_226

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_243 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_244 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_105

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_255 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_261 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_116

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_267 :
    Nat :=
  Nat.mul (nat_lit 65536) ec76064_4235_1_255

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_270 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_274 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_279 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_4235_1_274

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_280 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_282 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_289 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_292 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_301 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_159

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_302 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_159

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_313 :
    Nat :=
  ec76064_4235_1_194 ec76064_4235_1_174

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_316 :
    Nat :=
  ec76064_4235_1_195 ec76064_4235_1_174

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_322 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_4235_1_316

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_336 :
    Nat :=
  Nat.add ec76064_4235_1_231 ec76064_4235_1_215

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_341 :
    Nat :=
  Nat.add ec76064_4235_1_223 ec76064_4235_1_238

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_346 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1048573)) ec76064_4235_1_336

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_348 :
    Nat :=
  Nat.add ec76064_4235_1_243 ec76064_4235_1_227

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_351 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8912878)) ec76064_4235_1_341

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_352 :
    Nat :=
  Nat.add ec76064_4235_1_244 ec76064_4235_1_230

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_356 :
    Nat :=
  ec76064_4235_1_15 ec76064_4235_1_352

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_361 :
    Nat :=
  Nat.add ec76064_4235_1_322 ec76064_4235_1_202

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_365 :
    Nat :=
  Nat.add ec76064_4235_1_236 ec76064_4235_1_289

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_368 :
    Nat :=
  Nat.add ec76064_4235_1_279 ec76064_4235_1_261

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_369 :
    Nat :=
  Nat.add ec76064_4235_1_222 ec76064_4235_1_313

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_372 :
    Nat :=
  ec76064_4235_1_15 ec76064_4235_1_365

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_375 :
    Nat :=
  Nat.add ec76064_4235_1_280 ec76064_4235_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_377 :
    Nat :=
  ec76064_4235_1_28 ec76064_4235_1_369

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_379 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 33554431)) ec76064_4235_1_368

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_380 :
    Nat :=
  Nat.add ec76064_4235_1_292 ec76064_4235_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_381 :
    Nat :=
  ec76064_4235_1_28 ec76064_4235_1_375

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_384 :
    Nat :=
  ec76064_4235_1_15 ec76064_4235_1_380

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_386 :
    Nat :=
  Nat.add ec76064_4235_1_301 ec76064_4235_1_282

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_394 :
    Nat :=
  ec76064_4235_1_28 ec76064_4235_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_409 :
    Nat :=
  Nat.add ec76064_4235_1_239 ec76064_4235_1_351

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_412 :
    Nat :=
  Nat.add ec76064_4235_1_267 ec76064_4235_1_348

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_415 :
    Nat :=
  ec76064_4235_1_15 ec76064_4235_1_412

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_421 :
    Nat :=
  Nat.add ec76064_4235_1_361 ec76064_4235_1_302

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_425 :
    Nat :=
  ec76064_4235_1_28 ec76064_4235_1_421

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_429 :
    Nat :=
  Nat.add ec76064_4235_1_377 ec76064_4235_1_346

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_437 :
    Nat :=
  Nat.add ec76064_4235_1_379 ec76064_4235_1_394

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_442 :
    Nat :=
  Nat.add ec76064_4235_1_384 ec76064_4235_1_409

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_443 :
    Nat :=
  Nat.add ec76064_4235_1_372 ec76064_4235_1_415

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_457 :
    Nat :=
  Nat.add ec76064_4235_1_356 ec76064_4235_1_437

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_464 :
    Nat :=
  Nat.add ec76064_4235_1_381 ec76064_4235_1_443

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_465 :
    Nat :=
  Nat.add ec76064_4235_1_425 ec76064_4235_1_429

omit [Fintype I] in
theorem ec76064_4235_1_483 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_192 (ec76064_4235_1_468 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)

omit [Fintype I] in
theorem ec76064_4235_1_484 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) d t :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)

omit [Fintype I] in
theorem ec76064_4235_1_485 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_192 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)

omit [Fintype I] in
theorem ec76064_4235_1_486 :
    ∀ (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11528031004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11528031004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11528031004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_192 d) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)

omit [Fintype I] in
theorem ec76064_4235_1_487 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_4235_1_482 B K)

omit [Fintype I] in
theorem ec76064_4235_1_488 :
    ∀ (B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.mul (Nat.succ n) k) s :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_4235_1_482 B K)

omit [Fintype I] in
theorem ec76064_4235_1_489 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add k l) Bool.true :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_4235_1_482 B K)

omit [Fintype I] in
theorem ec76064_4235_1_490 :
    ∀ (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add k l) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_4235_1_482 B K)

omit [Fintype I] in
theorem ec76064_4235_1_492 :
    ∀ (B K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_482 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_4235_1_482 B K)

omit [Fintype I] in
theorem ec76064_4235_1_493 :
    ∀ (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add k l) (Bool.or s t) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_4235_1_482 B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_522 :
    Nat :=
  Nat.add ec76064_4235_1_442 ec76064_4235_1_457

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_524 :
    Nat :=
  Nat.add ec76064_4235_1_465 ec76064_4235_1_464

omit [Fintype I] in
theorem ec76064_4235_1_527 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_174 (ec76064_4235_1_461 B K) :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_174 ec76064_4235_1_31 (ec76064_4235_1_461 B K) (ec76064_4235_1_483 B K)

omit [Fintype I] in
theorem ec76064_4235_1_532 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_159 (ec76064_4235_1_454 B K) :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_159 ec76064_4235_1_38 (ec76064_4235_1_454 B K) (ec76064_4235_1_527 B K)

omit [Fintype I] in
theorem ec76064_4235_1_537 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_138 (ec76064_4235_1_450 B) :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_138 (ec76064_4235_1_8 K) (ec76064_4235_1_450 B) (ec76064_4235_1_532 B K)

omit [Fintype I] in
theorem ec76064_4235_1_540 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_134 (ec76064_4235_1_432 B) :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_134 ec76064_4235_1_172 (ec76064_4235_1_432 B) (ec76064_4235_1_537 B K)

omit [Fintype I] in
theorem ec76064_4235_1_544 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_127 (ec76064_4235_1_428 B) :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_127 (ec76064_4235_1_19 B) (ec76064_4235_1_428 B) (ec76064_4235_1_540 B K)

omit [Fintype I] in
theorem ec76064_4235_1_545 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)) (ec76064_4235_1_19 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_192 ec76064_4235_1_127) :=
  fun (B K : Real) ↦ ec76064_4235_1_485 B K ec76064_4235_1_127 (ec76064_4235_1_19 B) (ec76064_4235_1_428 B) (ec76064_4235_1_540 B K)

omit [Fintype I] in
theorem ec76064_4235_1_550 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_116 (ec76064_4235_1_418 B) :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_116 (ec76064_4235_1_162 B) (ec76064_4235_1_418 B) (ec76064_4235_1_544 B K)

omit [Fintype I] in
theorem ec76064_4235_1_554 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_105 (ec76064_4235_1_376 B) :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_105 (ec76064_4235_1_148 B) (ec76064_4235_1_376 B) (ec76064_4235_1_550 B K)

omit [Fintype I] in
theorem ec76064_4235_1_558 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_79 ec76064_4235_1_323 :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_79 (ec76064_4235_1_171 B) ec76064_4235_1_323 (ec76064_4235_1_554 B K)

omit [Fintype I] in
theorem ec76064_4235_1_560 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_53 ec76064_4235_1_167 :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_53 ec76064_4235_1_177 ec76064_4235_1_167 (ec76064_4235_1_558 B K)

omit [Fintype I] in
theorem ec76064_4235_1_564 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K)) ec76064_4235_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_192 ec76064_4235_1_21) :=
  fun (B K : Real) ↦ ec76064_4235_1_485 B K ec76064_4235_1_21 ec76064_4235_1_68 ec76064_4235_1_104 (ec76064_4235_1_560 B K)

omit [Fintype I] in
theorem ec76064_4235_1_565 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11528031004) ec76064_4235_1_192 (ec76064_4235_1_468 B K) ec76064_4235_1_21 ec76064_4235_1_104 :=
  fun (B K : Real) ↦ ec76064_4235_1_484 B K ec76064_4235_1_21 ec76064_4235_1_68 ec76064_4235_1_104 (ec76064_4235_1_560 B K)

omit [Fintype I] in
theorem ec76064_4235_1_575 :
    ∀ (B K : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec76064_4235_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec76064_4235_1_177) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_223 ec76064_4235_1_238) Bool.true :=
  fun (B K : Real) ↦ ec76064_4235_1_489 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec76064_4235_1_68) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec76064_4235_1_177) ec76064_4235_1_223 ec76064_4235_1_238 (ec76064_4235_1_492 B K ec76064_4235_1_68 ec76064_4235_1_212 (nat_lit 69) (ec76064_4235_1_486 B K ec76064_4235_1_21 ec76064_4235_1_68 ec76064_4235_1_104 (ec76064_4235_1_560 B K))) (ec76064_4235_1_487 B K ec76064_4235_1_177 ec76064_4235_1_225 (nat_lit 100) (ec76064_4235_1_485 B K ec76064_4235_1_53 ec76064_4235_1_177 ec76064_4235_1_167 (ec76064_4235_1_558 B K)))

omit [Fintype I] in
theorem ec76064_4235_1_576 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_223 ec76064_4235_1_238) Bool.true :=
  fun (B K : Real) ↦ ec76064_4235_1_575 B K OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit [Fintype I] in
theorem ec76064_4235_1_584 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.mul (Nat.succ (nat_lit 8912878)) ec76064_4235_1_341) Bool.true :=
  fun (B K : Real) ↦ ec76064_4235_1_488 B K ec76064_4235_1_341 Bool.true (nat_lit 8912878) (ec76064_4235_1_576 B K)

omit [Fintype I] in
theorem ec76064_4235_1_597 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_379 ec76064_4235_1_394) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec76064_4235_1_493 B K ec76064_4235_1_379 ec76064_4235_1_394 Bool.false Bool.false (ec76064_4235_1_488 B K ec76064_4235_1_368 Bool.false (nat_lit 33554431) (ec76064_4235_1_490 B K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec76064_4235_1_19 B)) (ec76064_4235_1_162 B) ec76064_4235_1_279 ec76064_4235_1_261 (ec76064_4235_1_492 B K (ec76064_4235_1_19 B) ec76064_4235_1_274 (nat_lit 8) (ec76064_4235_1_486 B K ec76064_4235_1_127 (ec76064_4235_1_19 B) (ec76064_4235_1_428 B) (ec76064_4235_1_540 B K))) (ec76064_4235_1_485 B K ec76064_4235_1_116 (ec76064_4235_1_162 B) (ec76064_4235_1_418 B) (ec76064_4235_1_544 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false B ec76064_4235_1_55 (@Eq.refl.{1} Bool Bool.true)).2.2.1)) (ec76064_4235_1_488 B K ec76064_4235_1_386 Bool.false (nat_lit 268434943) (ec76064_4235_1_490 B K ec76064_4235_1_38 ec76064_4235_1_172 ec76064_4235_1_301 ec76064_4235_1_282 (ec76064_4235_1_486 B K ec76064_4235_1_159 ec76064_4235_1_38 (ec76064_4235_1_454 B K) (ec76064_4235_1_527 B K)) (ec76064_4235_1_485 B K ec76064_4235_1_134 ec76064_4235_1_172 (ec76064_4235_1_432 B) (ec76064_4235_1_537 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec76064_4235_1_149 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec76064_4235_1_610 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_239 ec76064_4235_1_351) (Bool.or Bool.true Bool.true) :=
  fun (B K : Real) ↦ ec76064_4235_1_493 B K ec76064_4235_1_239 ec76064_4235_1_351 Bool.true Bool.true (ec76064_4235_1_488 B K ec76064_4235_1_226 Bool.true (nat_lit 78117738) (ec76064_4235_1_489 B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_4235_1_68 (nat_lit 0) ec76064_4235_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_4235_1_482 B K)) (ec76064_4235_1_564 B K) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec76064_4235_1_584 B K)

omit [Fintype I] in
theorem ec76064_4235_1_620 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_482 B K) (Nat.add ec76064_4235_1_356 ec76064_4235_1_437) (Bool.or Bool.false Bool.false) :=
  fun (B K : Real) ↦ ec76064_4235_1_493 B K ec76064_4235_1_356 ec76064_4235_1_437 Bool.false Bool.false (ec76064_4235_1_488 B K ec76064_4235_1_352 Bool.false (nat_lit 511) (ec76064_4235_1_490 B K (ec76064_4235_1_148 B) (ec76064_4235_1_171 B) ec76064_4235_1_244 ec76064_4235_1_230 (ec76064_4235_1_486 B K ec76064_4235_1_105 (ec76064_4235_1_148 B) (ec76064_4235_1_376 B) (ec76064_4235_1_550 B K)) (ec76064_4235_1_485 B K ec76064_4235_1_79 (ec76064_4235_1_171 B) ec76064_4235_1_323 (ec76064_4235_1_554 B K)) (ec76064_4235_1_158 B).2)) (ec76064_4235_1_597 B K)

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

@[reducible] noncomputable def ec70422_944_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70422_944_1_15

@[reducible] noncomputable def ec70422_944_1_28 :
    Nat :=
  ec70422_944_1_27 (nat_lit 1)

@[reducible] noncomputable def ec70422_944_1_40 :
    Nat :=
  Nat.add (nat_lit 0) ec70422_944_1_28

@[reducible] noncomputable def ec70422_944_1_48 :
    Nat :=
  ec70422_944_1_27 ec70422_944_1_10

@[reducible] noncomputable def ec70422_944_1_64 :
    Nat :=
  ec70422_944_1_6 ec70422_944_1_40

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeIdealDescent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent for the derivative ideal

The high-index projection argument from `OAI.NumberTheory.ABC.Zero` carries
through with certificates of ideal membership. For a determinant it suffices
to impose the index condition on one column.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [CharP K p]
variable {F f : WP σ s K} {e a : ℕ} {d r : ℝ} {k l : Fin s}

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) r f) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump^[t.card] a * P[k]) (r - jump^[t.card] a * P[l]) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf₀, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, hkill⟩ := ih
    obtain ⟨q, hq₀, hq, hqi, hpres⟩ := eliminate hkl i hg₀ hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq₀, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

local notation "b" => Fintype.card σ

/-- Eliminate all and take a power to build in some room for
further losses of index. -/
theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) P[k] f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (rise b a * P[k]) ((b + 1 : ℝ) * P[k]) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_set hkl hf₀ hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, pow_ne_zero _ hq₀, (hq.pow (2 * (b + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (P[k]), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise b a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]

variable [NeZero s]

/-- Kill the base derivations by taking cheap further derivatives.
The top kills ensure nilpotency with exponent at most `p ^ k`. -/
theorem kill_base (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e d r f)
    (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e d (r - t.card * P[k]) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, hf₀, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg₀ he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, hne, (hg.tangent i 0 n).mono le_rfl ?_, fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n

variable [PerfectRing K p] [Fintype σ]

/-- The level descent. -/
theorem descend (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) P[k] f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F (e + 1) (rise b a * P[l]) P[l] g := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_all hkl ha hf₀ hf
  obtain ⟨u, hu₀, hu, _, hbase⟩ := kill_base hq₀ hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  have hp := (Fact.out (p := p.Prime)).ne_zero
  exact ⟨g, (pow_ne_zero_iff hp).mp hu₀, hu.root⟩

/-- Iterate to level zero, where the degree bound puts the polynomial
on the base slots alone. Twisting the coefficients by Frobenius then gives
a representation in the ideal after substitution of the corresponding
powers of the base slots.

Here we descend from level `k` having already taken `e` roots. -/
theorem project (k a : ℕ) (hk : k < s) (he : e + k = s - 1)
    (ha : (rise b)^[k] a < p)
    (hf₀ : f ≠ 0)
    (hf : DerivativeCertificate p F e (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ (rise b)^[k] a ∧
      IdealRep p F ((p : ℝ) ^ (s - 1) * (rise b)^[k] a)
        (aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g) := by
  induction k generalizing a e f with
  | zero =>
    rw [Nat.add_zero] at he
    subst e
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    have hg : g ≠ 0 := fun h => hf₀ (by rw [h, map_zero])
    refine ⟨map (iterateFrobenius K p (s - 1)) g, ?_, (deg_one_nat_iff _).mp (hd.map _), ?_⟩
    · exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (RingHom.injective _))).mpr hg
    · have repr := hf.rep 0 (by simp)
      rw [invDeriv_zero, ← iterateFrobenius_def, rename_eq_aeval, map_aeval] at repr
      rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, RingHom.iterateFrobenius_comm]
      exact repr
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq₀, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf₀ hf
    exact ih _ (by omega) (by omega) ha hq₀ hq

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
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

@[reducible] noncomputable def ec74239_1292_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec74239_1292_1_21 ec74239_1292_1_162

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


