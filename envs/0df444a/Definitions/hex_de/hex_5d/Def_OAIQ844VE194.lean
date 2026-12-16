-- Prove2me | Definitions.hex_de.hex_5d.Def_OAIQ844VE194
-- name    : OAIQ844VE194
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:27:13.230308+00:00
-- url     : https://prove2.me/theorems/de5da273-84d1-556b-8a10-d345476b491c
-- title:
--   Definitions bundle OAIQ844VE194 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 75 declarations of OpenAI's Lean: 11 definitions and 64 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_95`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeScales`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE172`, `OAIQ844VE173`, `OAIQ844VE174`, `OAIQ844VE175`, `OAIQ844VE176`, `OAIQ844VE177`, `OAIQ844VE178` and `OAIQ844VE179` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE208`, `OAIQ844VE209`, `OAIQ844VE210`, `OAIQ844VE212` and `OAIQ844VE213`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Analysis.RCLike.Extend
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
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_46.hex_e2.Def_OAIQ844VE172
import Definitions.hex_49.hex_a7.Def_OAIQ844VE173
import Definitions.hex_92.hex_91.Def_OAIQ844VE174
import Definitions.hex_64.hex_e6.Def_OAIQ844VE175
import Definitions.hex_ab.hex_b4.Def_OAIQ844VE176
import Definitions.hex_28.hex_52.Def_OAIQ844VE177
import Definitions.hex_c3.hex_3b.Def_OAIQ844VE178
import Definitions.hex_9a.hex_1d.Def_OAIQ844VE179

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

local notation "Q" => lastWeight p a.s
local notation "smallFac" => basePower p a.s (some a.d)
local notation "largeFac" => basePower p a.s none ^ a.L * smallFac

/-! ## Digit substitution -/

lemma pull_mult :
    (aeval (fun j => X (j, 0)) a.mult) ^ Q = a.pull largeFac := by
  rw [pull_large, pull_base, mult, map_mul, map_pow, aeval_X, mul_pow, pow_right_comm]
  rfl

/-! ## Degree and energy bounds -/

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
theorem ec27162_4222_1_1646 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) A ec27162_4222_1_724 → @LE.le.{0} Real Real.instLE (ec27162_4222_1_443 A D κ H c S) A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_687 ec27162_4222_1_724) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1510 A D κ H c B S (ec27162_4222_1_443 A D κ H c S) A ec27162_4222_1_687 ec27162_4222_1_724 (ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_370 (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1463 A D κ H c B S) (ec27162_4222_1_1621 A D κ H c B S))

omit g in
theorem ec27162_4222_1_1651 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_660 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1505 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S)) (Nat.add ec27162_4222_1_682 ec27162_4222_1_660) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1512 A D κ H c B S (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_682 ec27162_4222_1_660 (ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_370 (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1463 A D κ H c B S) (ec27162_4222_1_1621 A D κ H c B S))

omit g in
theorem ec27162_4222_1_1678 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_1126 A D κ H c S) ec27162_4222_1_1034 → @Eq.{1} Real (ec27162_4222_1_1120 A D κ H c S) (ec27162_4222_1_1126 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1018 ec27162_4222_1_1034) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1567 A D κ H c B S (ec27162_4222_1_1120 A D κ H c S) (ec27162_4222_1_1126 A D κ H c S) ec27162_4222_1_1018 ec27162_4222_1_1034 (ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_633 (ec27162_4222_1_1120 A D κ H c S) (ec27162_4222_1_1549 A D κ H c B S) (ec27162_4222_1_1604 A D κ H c B S))

omit g in
theorem ec27162_4222_1_1702 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_1306 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_612) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_612 (ec27162_4222_1_1306 A D κ H c S) (ec27162_4222_1_1531 A D κ H c B S) (ec27162_4222_1_1630 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1715 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_713 ec27162_4222_1_790) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1510 A D κ H c B S A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_713 ec27162_4222_1_790 (ec27162_4222_1_1504 A D κ H c B S ec27162_4222_1_399 A (ec27162_4222_1_1467 A D κ H c B S) (ec27162_4222_1_1607 A D κ H c B S)) (ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_463 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1472 A D κ H c B S) (ec27162_4222_1_1581 A D κ H c B S))

omit g in
theorem ec27162_4222_1_1716 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_713 ec27162_4222_1_790) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1715 A D κ H c B S (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut_ge A)

omit g in
theorem ec27162_4222_1_1732 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 65535)) ec27162_4222_1_1093) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_1093 Bool.false (nat_lit 65535) (ec27162_4222_1_1716 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1750 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) ec27162_4222_1_1295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_1106 ec27162_4222_1_1295) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1511 A D κ H c B S ec27162_4222_1_1106 ec27162_4222_1_1295 Bool.false Bool.false (ec27162_4222_1_1732 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1755 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_77 A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_595) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_595 (ec27162_4222_1_77 A) (ec27162_4222_1_1530 A D κ H c B S) (ec27162_4222_1_1703 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1771 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_1120 A D κ H c S) (ec27162_4222_1_1126 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1018 ec27162_4222_1_1034) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1678 A D κ H c B S (ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_667 (ec27162_4222_1_1126 A D κ H c S) (ec27162_4222_1_1553 A D κ H c B S) (ec27162_4222_1_1558 A D κ H c B S))

omit g in
theorem ec27162_4222_1_1774 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1018 ec27162_4222_1_1034) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1771 A D κ H c B S (ec27162_4222_1_1101 A D κ H c S)

omit g in
theorem ec27162_4222_1_1790 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_443 A D κ H c S) A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_687 ec27162_4222_1_724) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1646 A D κ H c B S (ec27162_4222_1_1508 A D κ H c B S ec27162_4222_1_399 A (ec27162_4222_1_1467 A D κ H c B S) (ec27162_4222_1_1607 A D κ H c B S))

omit g in
theorem ec27162_4222_1_1793 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.add ec27162_4222_1_687 ec27162_4222_1_724) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1790 A D κ H c B S (ec27162_4222_1_149 A D κ H c S)

omit g in
theorem ec27162_4222_1_1810 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1505 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 65535)) ec27162_4222_1_1058) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1509 A D κ H c B S ec27162_4222_1_1058 Bool.false (nat_lit 65535) (ec27162_4222_1_1793 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1811 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_1342 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 ec27162_4222_1_548) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_548 (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1520 A D κ H c B S) (ec27162_4222_1_1754 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1813 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_1342 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_548) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_548 (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1520 A D κ H c B S) (ec27162_4222_1_1754 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1814 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 6553599)) ec27162_4222_1_1243) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_1243 Bool.false (nat_lit 6553599) (ec27162_4222_1_1774 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1847 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_170 ec27162_4222_1_746 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_170) (Nat.add ec27162_4222_1_994 ec27162_4222_1_746) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1568 A D κ H c B S (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_170 ec27162_4222_1_994 ec27162_4222_1_746 (ec27162_4222_1_1813 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1851 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_1341 A D κ H c S) ec27162_4222_1_1216 → @Eq.{1} Real (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1341 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_992 ec27162_4222_1_1216) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1567 A D κ H c B S (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1341 A D κ H c S) ec27162_4222_1_992 ec27162_4222_1_1216 (ec27162_4222_1_1811 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1899 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_1363 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 ec27162_4222_1_482) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_482 (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1493 A D κ H c B S) (ec27162_4222_1_1871 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1924 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_1361 A D κ H c S) ec27162_4222_1_1196 → @Eq.{1} Real (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1361 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_948 ec27162_4222_1_1196) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1567 A D κ H c B S (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1361 A D κ H c S) ec27162_4222_1_948 ec27162_4222_1_1196 (ec27162_4222_1_1899 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1945 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 ec27162_4222_1_422) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_422 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1489 A D κ H c B S) (ec27162_4222_1_1926 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1960 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_77 A) ec27162_4222_1_1003 → @Eq.{1} Real (ec27162_4222_1_77 A) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_905 ec27162_4222_1_1003) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1572 A D κ H c B S (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_77 A) ec27162_4222_1_905 ec27162_4222_1_1003 (ec27162_4222_1_1945 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1964 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_809 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_412) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_412 (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1470 A D κ H c B S) (ec27162_4222_1_1944 A D κ H c B S)

omit g in
theorem ec27162_4222_1_1981 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_1306 A D κ H c S) ec27162_4222_1_1010 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1306 A D κ H c S)) (Nat.add ec27162_4222_1_890 ec27162_4222_1_1010) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1568 A D κ H c B S (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1306 A D κ H c S) ec27162_4222_1_890 ec27162_4222_1_1010 (ec27162_4222_1_1964 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2005 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_443 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_273) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_273 (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1464 A D κ H c B S) (ec27162_4222_1_1985 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2017 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_994 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S)) (Nat.add ec27162_4222_1_857 ec27162_4222_1_994) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1568 A D κ H c B S (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_857 ec27162_4222_1_994 (ec27162_4222_1_2005 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2019 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_1344 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 ec27162_4222_1_209) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_209 (ec27162_4222_1_1344 A D κ H c S) (ec27162_4222_1_1392 A D κ H c B S) (ec27162_4222_1_2006 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2020 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (ec27162_4222_1_1344 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_209) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_209 (ec27162_4222_1_1344 A D κ H c S) (ec27162_4222_1_1392 A D κ H c B S) (ec27162_4222_1_2006 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2024 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1344 A D κ H c S))) (Nat.mul (nat_lit 65536) ec27162_4222_1_833) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1569 A D κ H c B S (ec27162_4222_1_1344 A D κ H c S) ec27162_4222_1_833 (nat_lit 65536) (ec27162_4222_1_2019 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2025 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) ec27162_4222_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 ec27162_4222_1_132) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S ec27162_4222_1_132 ec27162_4222_1_475 (ec27162_4222_1_1382 A D κ H c B S) (ec27162_4222_1_2021 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2028 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_508 ec27162_4222_1_834 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1344 A D κ H c S) ec27162_4222_1_508) (Nat.add ec27162_4222_1_822 ec27162_4222_1_834) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1568 A D κ H c B S (ec27162_4222_1_1344 A D κ H c S) ec27162_4222_1_508 ec27162_4222_1_822 ec27162_4222_1_834 (ec27162_4222_1_2020 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2031 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec27162_4222_1_475) (Nat.mul (nat_lit 1) ec27162_4222_1_819) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1566 A D κ H c B S ec27162_4222_1_475 ec27162_4222_1_819 (nat_lit 1) (ec27162_4222_1_2025 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2033 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_4222_1_1364 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_4222_1_678 ec27162_4222_1_69) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1557 A D κ H c B S ec27162_4222_1_69 (ec27162_4222_1_1364 A D κ H c S) (ec27162_4222_1_464 B) (ec27162_4222_1_2027 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2036 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_170) ec27162_4222_1_1159 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1344 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_170) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_853 ec27162_4222_1_1159) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1570 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1344 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_170) ec27162_4222_1_853 ec27162_4222_1_1159 (ec27162_4222_1_2024 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2047 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1344 A D κ H c S) ec27162_4222_1_508) ec27162_4222_1_1123 → @LE.le.{0} Real Real.instLE (ec27162_4222_1_1364 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1344 A D κ H c S) ec27162_4222_1_508) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_780 ec27162_4222_1_1123) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1564 A D κ H c B S (ec27162_4222_1_1364 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1344 A D κ H c S) ec27162_4222_1_508) ec27162_4222_1_780 ec27162_4222_1_1123 (ec27162_4222_1_2033 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2050 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_809 A D κ H c S) (ec27162_4222_1_1306 A D κ H c S)) (Nat.add ec27162_4222_1_890 ec27162_4222_1_1010) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1981 A D κ H c B S (ec27162_4222_1_1702 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2051 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_77 A) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_905 ec27162_4222_1_1003) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1960 A D κ H c B S (ec27162_4222_1_1755 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2052 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_905 ec27162_4222_1_1003) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2051 A D κ H c B S (ec27162_4222_1_53 A)

omit g in
theorem ec27162_4222_1_2055 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7922816249581759354560551321600) ec27162_4222_1_678 (ec27162_4222_1_1554 A D κ H c B S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_678 (nat_lit 1)) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1562 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7922816249581759354560551321600)) (ec27162_4222_1_2044 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2060 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1219) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_1219 Bool.false (nat_lit 1638399) (ec27162_4222_1_2052 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2062 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_4222_1_102) (Nat.mul (nat_lit 70) ec27162_4222_1_720) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1573 A D κ H c B S (nat_lit 70) (ec27162_4222_1_2055 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2063 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_4222_1_102) (Nat.mul (nat_lit 1048576) ec27162_4222_1_720) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1573 A D κ H c B S (nat_lit 1048576) (ec27162_4222_1_2055 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2071 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_1302 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1224 ec27162_4222_1_1302) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1565 A D κ H c B S ec27162_4222_1_1224 ec27162_4222_1_1302 Bool.false Bool.false (ec27162_4222_1_2060 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2088 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_443 A D κ H c S) (ec27162_4222_1_1342 A D κ H c S)) (Nat.add ec27162_4222_1_857 ec27162_4222_1_994) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2017 A D κ H c B S (ec27162_4222_1_1813 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2104 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_1342 A D κ H c S) (ec27162_4222_1_1341 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_992 ec27162_4222_1_1216) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1851 A D κ H c B S (ec27162_4222_1_2050 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2105 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_992 ec27162_4222_1_1216) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2104 A D κ H c B S (ec27162_4222_1_1336 A D κ H c S)

omit g in
theorem ec27162_4222_1_2115 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_170) (Nat.add ec27162_4222_1_994 ec27162_4222_1_746) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1847 A D κ H c B S (ec27162_4222_1_2063 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2116 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 3276799)) ec27162_4222_1_1299) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_1299 Bool.false (nat_lit 3276799) (ec27162_4222_1_2105 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2140 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_1363 A D κ H c S) (ec27162_4222_1_1361 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_948 ec27162_4222_1_1196) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1924 A D κ H c B S (ec27162_4222_1_2088 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2141 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1556 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1344 A D κ H c S) ec27162_4222_1_508) (Nat.add ec27162_4222_1_822 ec27162_4222_1_834) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2028 A D κ H c B S (ec27162_4222_1_2031 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2142 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_948 ec27162_4222_1_1196) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2140 A D κ H c B S (ec27162_4222_1_1354 A D κ H c S)

omit g in
theorem ec27162_4222_1_2143 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1284) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_1284 Bool.false (nat_lit 1638399) (ec27162_4222_1_2142 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2144 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_1390 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1287 ec27162_4222_1_1390) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1565 A D κ H c B S ec27162_4222_1_1287 ec27162_4222_1_1390 Bool.false Bool.false (ec27162_4222_1_2143 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2160 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_1344 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1342 A D κ H c S) ec27162_4222_1_170) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_853 ec27162_4222_1_1159) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2036 A D κ H c B S (ec27162_4222_1_2115 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2161 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_853 ec27162_4222_1_1159) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2160 A D κ H c B S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_4222_1_1342 A D κ H c S)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec27162_4222_1_1340 A D κ H c S)).1)

omit g in
theorem ec27162_4222_1_2162 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1253) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1571 A D κ H c B S ec27162_4222_1_1253 Bool.true (nat_lit 1638399) (ec27162_4222_1_2161 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2163 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) ec27162_4222_1_1109 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1257 ec27162_4222_1_1109) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1565 A D κ H c B S ec27162_4222_1_1257 ec27162_4222_1_1109 Bool.true Bool.true (ec27162_4222_1_2162 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2164 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1224 ec27162_4222_1_1302) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2071 A D κ H c B S (ec27162_4222_1_2116 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2169 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_1364 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_1344 A D κ H c S) ec27162_4222_1_508) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_780 ec27162_4222_1_1123) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2047 A D κ H c B S (ec27162_4222_1_2141 A D κ H c B S)

omit g in
theorem ec27162_4222_1_2175 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1556 A D κ H c B S) (Nat.add ec27162_4222_1_1287 ec27162_4222_1_1390) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_2144 A D κ H c B S (ec27162_4222_1_2164 A D κ H c B S)

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeScales
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

lemma K_pos : 0 < g.K := lt_of_lt_of_le (by norm_num) g.K_large

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

/-- Residual weight-degree budget per `K`, allowing amplification on the low side
(`false`). -/
def rate : Bool → ℝ
  | false => g.low + g.margin
  | true => g.C

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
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

@[reducible] noncomputable def ec74239_1292_1_95 :
    Nat :=
  ec74239_1292_1_89 (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_104 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_1292_1_95

@[reducible] noncomputable def ec74239_1292_1_113 :
    Nat :=
  ec74239_1292_1_87 ec74239_1292_1_18

@[reducible] noncomputable def ec74239_1292_1_114 :
    Nat :=
  ec74239_1292_1_89 ec74239_1292_1_18

@[reducible] noncomputable def ec74239_1292_1_122 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_1292_1_114

@[reducible] noncomputable def ec74239_1292_1_123 :
    Nat :=
  ec74239_1292_1_89 ec74239_1292_1_40

@[reducible] noncomputable def ec74239_1292_1_124 :
    Nat :=
  ec74239_1292_1_87 ec74239_1292_1_40

@[reducible] noncomputable def ec74239_1292_1_131 :
    Nat :=
  ec74239_1292_1_87 ec74239_1292_1_63

@[reducible] noncomputable def ec74239_1292_1_152 :
    Nat :=
  Nat.add ec74239_1292_1_123 ec74239_1292_1_113

@[reducible] noncomputable def ec74239_1292_1_157 :
    Nat :=
  ec74239_1292_1_6 ec74239_1292_1_152

theorem ec74239_1292_1_184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec74239_1292_1_51 (ec74239_1292_1_177 P) ec74239_1292_1_51 (ec74239_1292_1_177 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000002640) ec74239_1292_1_51 (ec74239_1292_1_177 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


