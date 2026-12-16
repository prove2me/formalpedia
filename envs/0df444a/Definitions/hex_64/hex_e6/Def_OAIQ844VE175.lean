-- Prove2me | Definitions.hex_64.hex_e6.Def_OAIQ844VE175
-- name    : OAIQ844VE175
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:06:51.979967+00:00
-- url     : https://prove2.me/theorems/64e602fb-776e-5c4f-83eb-20634b921a6f
-- title:
--   Definitions bundle OAIQ844VE175 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 65 declarations of OpenAI's Lean: 8 definitions and 57 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.label`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_71`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_78`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_86`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_94`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_99`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE148`, `OAIQ844VE154`, `OAIQ844VE155`, `OAIQ844VE156`, `OAIQ844VE157` and `OAIQ844VE158` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE189`, `OAIQ844VE191`, `OAIQ844VE194`, `OAIQ844VE196` and `OAIQ844VE199`.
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
import Definitions.hex_8c.hex_be.Def_OAIQ844VE148
import Definitions.hex_cf.hex_27.Def_OAIQ844VE154
import Definitions.hex_4c.hex_c8.Def_OAIQ844VE155
import Definitions.hex_24.hex_6f.Def_OAIQ844VE156
import Definitions.hex_c5.hex_59.Def_OAIQ844VE157
import Definitions.hex_52.hex_52.Def_OAIQ844VE158

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

local notation "R" => WP (Option a.ι) a.s (ZMod p)
local notation "Q" => lastWeight p a.s
local notation "θ" => basePower p a.s (ι := a.Axis) none
local notation "smallFac" => basePower p a.s (some a.d)
local notation "largeFac" => basePower p a.s none ^ a.L * smallFac

/-! ## Digit substitution -/

lemma jet_pull (x : a.Axis → ℤ) {f g : R} {d : ℝ}
    (h : Jet (center p a.s (a.decode x)) d f g) :
    Jet (center p a.s x) d (a.pull f) (a.pull g) := by
  apply Jet.expandW
  simpa only [eval_input] using h

lemma pull_base (i) :
    a.pull (basePower p a.s i) = (aeval (fun j => X (j, 0)) (a.code i)) ^ Q := by
  rw [basePower, map_pow, pull, waeval_X, ← W.base_apply, base_expandW, input, MvPolynomial.map_map,
    rename_eq_aeval, Subsingleton.elim (W.base.comp _) (algebraMap ℤ (ZMod p)),
    aeval_map_algebraMap]
  rfl

lemma pull_large :
    a.pull largeFac = θ ^ a.L * a.pull smallFac := by
  rw [map_mul, map_pow, pull_base, code, Option.elim_none, aeval_X]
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
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

section

/-- New label predicate imposing the integer row equations. -/
def label (L : ℕ) (z : Vars' S → ℤ) : Prop :=
  S.label (z ∘ seed S) ∧
    ∀ i j, z (v S i j) = z (u S i) * atom S (z ∘ seed S) j +
      z none ^ L * z (seed S S.d) * z (w S i j)

end

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

namespace Setup

include g

omit g in
theorem ec27162_4222_1_1559 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_522 ec27162_4222_1_478) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_478 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1386 A D κ H c S) (ec27162_4222_1_1525 A D κ H c S)

omit g in
theorem ec27162_4222_1_1563 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_478 (ec27162_4222_1_1386 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_478 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1386 A D κ H c S) (ec27162_4222_1_1525 A D κ H c S)

omit g in
theorem ec27162_4222_1_1578 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_457 (ec27162_4222_1_1351 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_457 ec27162_4222_1_672 (ec27162_4222_1_1351 A D κ H c S) (ec27162_4222_1_1563 A D κ H c S)

omit g in
theorem ec27162_4222_1_1585 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_421 (ec27162_4222_1_1332 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_421 (ec27162_4222_1_77 A) (ec27162_4222_1_1332 A D κ H c S) (ec27162_4222_1_1578 A D κ H c S)

omit g in
theorem ec27162_4222_1_1591 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_394 (ec27162_4222_1_1304 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_394 (ec27162_4222_1_446 A) (ec27162_4222_1_1304 A D κ H c S) (ec27162_4222_1_1585 A D κ H c S)

omit g in
theorem ec27162_4222_1_1593 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_365 (ec27162_4222_1_1254 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_365 (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_1254 A D κ H c S) (ec27162_4222_1_1591 A D κ H c S)

omit g in
theorem ec27162_4222_1_1597 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_320 (ec27162_4222_1_1223 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_320 (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_1223 A D κ H c S) (ec27162_4222_1_1593 A D κ H c S)

omit g in
theorem ec27162_4222_1_1600 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S)) A (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_522 ec27162_4222_1_238) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_238 A (ec27162_4222_1_1191 A D κ H c S) (ec27162_4222_1_1597 A D κ H c S)

omit g in
theorem ec27162_4222_1_1601 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_238 (ec27162_4222_1_1191 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_238 A (ec27162_4222_1_1191 A D κ H c S) (ec27162_4222_1_1597 A D κ H c S)

omit g in
theorem ec27162_4222_1_1605 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_152 (ec27162_4222_1_957 A) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_152 (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_957 A) (ec27162_4222_1_1601 A D κ H c S)

omit g in
theorem ec27162_4222_1_1609 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_83 ec27162_4222_1_692 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_83 (ec27162_4222_1_435 A) ec27162_4222_1_692 (ec27162_4222_1_1605 A D κ H c S)

omit g in
theorem ec27162_4222_1_1612 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S) ec27162_4222_1_13 ec27162_4222_1_281 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1426 A D κ H c S ec27162_4222_1_13 ec27162_4222_1_475 ec27162_4222_1_281 (ec27162_4222_1_1609 A D κ H c S)

omit g in
theorem ec27162_4222_1_1617 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294901762435980390300) ec27162_4222_1_522 (ec27162_4222_1_1414 A D κ H c S)) ec27162_4222_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_4222_1_522 (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1419 A D κ H c S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4294901762435980390300)) (ec27162_4222_1_1612 A D κ H c S)

omit g in
theorem ec27162_4222_1_1622 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1420 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_4222_1_102) (Nat.mul (nat_lit 1048576) ec27162_4222_1_547) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1447 A D κ H c S (nat_lit 1048576) (ec27162_4222_1_1617 A D κ H c S)

omit g in
theorem ec27162_4222_1_1639 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1063 A D κ H c B S) (Nat.add ec27162_4222_1_328 ec27162_4222_1_352) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_4222_1_1063 A D κ H c B S) ec27162_4222_1_184 B ec27162_4222_1_328 ec27162_4222_1_352 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_4222_1_1063 A D κ H c B S) ec27162_4222_1_102 ec27162_4222_1_252 (nat_lit 1208925819614629173657600) (ec27162_4222_1_1064 A D κ H c B S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630420)) (ec27162_4222_1_1406 A D κ H c B S))) (ec27162_4222_1_1067 A D κ H c B S ec27162_4222_1_70 B (ec27162_4222_1_961 A D κ H c S) (ec27162_4222_1_1070 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec27162_4222_1_184 (ec27162_4222_1_56 A) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516699086852) ec27162_4222_1_122 (ec27162_4222_1_637 A) (Nat.add ec27162_4222_1_543 ec27162_4222_1_719) ec27162_4222_1_184 (ec27162_4222_1_56 A) (Nat.mul (nat_lit 1208925819614629173657600) ec27162_4222_1_206) (ec27162_4222_1_182 ec27162_4222_1_75) (ec27162_4222_1_938 A (nat_lit 1208925819614629173657600) (ec27162_4222_1_1331 A)) (ec27162_4222_1_772 A ec27162_4222_1_75 (ec27162_4222_1_56 A) (ec27162_4222_1_489 A) (ec27162_4222_1_768 A)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_769 A) ec27162_4222_1_543 ec27162_4222_1_719 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_4222_1_769 A) ec27162_4222_1_502 Bool.true (nat_lit 65535) (ec27162_4222_1_788 A ec27162_4222_1_179 (ec27162_4222_1_111 A) ec27162_4222_1_312 ec27162_4222_1_278 (ec27162_4222_1_782 A ec27162_4222_1_102 ec27162_4222_1_210 (nat_lit 18446744073709551616) (ec27162_4222_1_772 A (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852)) (ec27162_4222_1_1286 A))) (ec27162_4222_1_767 A ec27162_4222_1_2 (ec27162_4222_1_111 A) ec27162_4222_1_298 (ec27162_4222_1_1195 A)) (ec27162_4222_1_1616 A D κ H c B K g))) (ec27162_4222_1_788 A (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_4222_1_111 A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_56 A) ec27162_4222_1_170) ec27162_4222_1_368 ec27162_4222_1_524 (ec27162_4222_1_782 A (ec27162_4222_1_111 A) ec27162_4222_1_277 (nat_lit 65536) (ec27162_4222_1_772 A ec27162_4222_1_2 (ec27162_4222_1_111 A) ec27162_4222_1_298 (ec27162_4222_1_1195 A))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_4222_1_769 A) (ec27162_4222_1_56 A) ec27162_4222_1_170 ec27162_4222_1_371 ec27162_4222_1_267 (ec27162_4222_1_767 A ec27162_4222_1_75 (ec27162_4222_1_56 A) (ec27162_4222_1_489 A) (ec27162_4222_1_768 A)) (ec27162_4222_1_938 A (nat_lit 1048576) (ec27162_4222_1_1331 A))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_4222_1_56 A)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_4222_1_56 A) (ec27162_4222_1_63 A)))))) (ec27162_4222_1_226 A D κ H c B K g))

omit g in
theorem ec27162_4222_1_1645 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1063 A D κ H c B S) ec27162_4222_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1063 A D κ H c B S) (Nat.add ec27162_4222_1_520 ec27162_4222_1_545) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_4222_1_1063 A D κ H c B S) ec27162_4222_1_520 ec27162_4222_1_545 Bool.true Bool.false (ec27162_4222_1_1639 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1647 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_444 A D κ H c S) A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_729 ec27162_4222_1_661) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1433 A D κ H c S (ec27162_4222_1_444 A D κ H c S) A ec27162_4222_1_729 ec27162_4222_1_661 (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_365 (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_1254 A D κ H c S) (ec27162_4222_1_1591 A D κ H c S)) (ec27162_4222_1_1600 A D κ H c S)

omit g in
theorem ec27162_4222_1_1650 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_729 ec27162_4222_1_661) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1647 A D κ H c S (ec27162_4222_1_135 A D κ H c S)

omit g in
theorem ec27162_4222_1_1658 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_4222_1_672 ec27162_4222_1_193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_586 ec27162_4222_1_815) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1438 A D κ H c S ec27162_4222_1_193 ec27162_4222_1_672 ec27162_4222_1_586 ec27162_4222_1_815 (ec27162_4222_1_1431 A D κ H c S ec27162_4222_1_102 ec27162_4222_1_554 (nat_lit 10000000000) (ec27162_4222_1_1422 A D κ H c S (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4294901762435980390300)) (ec27162_4222_1_1612 A D κ H c S))) (ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_457 ec27162_4222_1_672 (ec27162_4222_1_1351 A D κ H c S) (ec27162_4222_1_1563 A D κ H c S))

omit g in
theorem ec27162_4222_1_1659 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1053) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_1053 Bool.false (nat_lit 1638399) (ec27162_4222_1_1650 A D κ H c S)

omit g in
theorem ec27162_4222_1_1661 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_586 ec27162_4222_1_815) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1658 A D κ H c S ec27162_4222_1_1052

omit g in
theorem ec27162_4222_1_1671 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_409 A) (ec27162_4222_1_227 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_840 ec27162_4222_1_1055) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1427 A D κ H c S (ec27162_4222_1_409 A) (ec27162_4222_1_227 A) ec27162_4222_1_840 ec27162_4222_1_1055 (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_504 (ec27162_4222_1_409 A) (ec27162_4222_1_1397 A D κ H c S) (ec27162_4222_1_1423 A D κ H c S)) (ec27162_4222_1_1439 A D κ H c S (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_102 ec27162_4222_1_829 ec27162_4222_1_547 (ec27162_4222_1_1559 A D κ H c S) (ec27162_4222_1_1617 A D κ H c S))

omit g in
theorem ec27162_4222_1_1673 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_840 ec27162_4222_1_1055) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1671 A D κ H c S (ec27162_4222_1_246 A)

omit g in
theorem ec27162_4222_1_1676 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 107372543974)) ec27162_4222_1_1051) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_1051 Bool.false (nat_lit 107372543974) (ec27162_4222_1_1661 A D κ H c S)

omit g in
theorem ec27162_4222_1_1679 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) ec27162_4222_1_1129 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1065 ec27162_4222_1_1129) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1065 ec27162_4222_1_1129 Bool.false Bool.true (ec27162_4222_1_1659 A D κ H c S)

omit g in
theorem ec27162_4222_1_1688 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 24)) ec27162_4222_1_1220) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_1220 Bool.false (nat_lit 24) (ec27162_4222_1_1673 A D κ H c S)

omit g in
theorem ec27162_4222_1_1699 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) ec27162_4222_1_1319 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1228 ec27162_4222_1_1319) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1228 ec27162_4222_1_1319 Bool.false Bool.true (ec27162_4222_1_1688 A D κ H c S)

omit g in
theorem ec27162_4222_1_1701 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1420 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_444 A D κ H c S) ec27162_4222_1_170) (Nat.add ec27162_4222_1_726 ec27162_4222_1_585) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1439 A D κ H c S (ec27162_4222_1_444 A D κ H c S) ec27162_4222_1_170 ec27162_4222_1_726 ec27162_4222_1_585 (ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_365 (ec27162_4222_1_444 A D κ H c S) (ec27162_4222_1_1254 A D κ H c S) (ec27162_4222_1_1591 A D κ H c S)) (ec27162_4222_1_1622 A D κ H c S)

omit g in
theorem ec27162_4222_1_1720 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1420 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_800 A D κ H c S) ec27162_4222_1_508) (Nat.add ec27162_4222_1_644 ec27162_4222_1_618) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1439 A D κ H c S (ec27162_4222_1_800 A D κ H c S) ec27162_4222_1_508 ec27162_4222_1_644 ec27162_4222_1_618 (ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_152 (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_957 A) (ec27162_4222_1_1601 A D κ H c S)) (ec27162_4222_1_1443 A D κ H c S ec27162_4222_1_475 ec27162_4222_1_574 (nat_lit 1) (ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_13 ec27162_4222_1_475 ec27162_4222_1_281 (ec27162_4222_1_1609 A D κ H c S)))

omit g in
theorem ec27162_4222_1_1734 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_1420 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_4222_1_435 A) ec27162_4222_1_170) (Nat.add ec27162_4222_1_611 ec27162_4222_1_585) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1439 A D κ H c S (ec27162_4222_1_435 A) ec27162_4222_1_170 ec27162_4222_1_611 ec27162_4222_1_585 (ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_83 (ec27162_4222_1_435 A) ec27162_4222_1_692 (ec27162_4222_1_1605 A D κ H c S)) (ec27162_4222_1_1622 A D κ H c S)

omit g in
theorem ec27162_4222_1_1746 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_4222_1_505 ec27162_4222_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_616 ec27162_4222_1_582) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1441 A D κ H c S ec27162_4222_1_505 ec27162_4222_1_166 ec27162_4222_1_616 ec27162_4222_1_582 (ec27162_4222_1_1431 A D κ H c S ec27162_4222_1_475 ec27162_4222_1_573 (nat_lit 100) (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_13 ec27162_4222_1_475 ec27162_4222_1_281 (ec27162_4222_1_1609 A D κ H c S))) (ec27162_4222_1_1447 A D κ H c S (nat_lit 70) (ec27162_4222_1_1617 A D κ H c S))

omit g in
theorem ec27162_4222_1_1749 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_616 ec27162_4222_1_582) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1746 A D κ H c S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit g in
theorem ec27162_4222_1_1757 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_733 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_642 ec27162_4222_1_1081) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1427 A D κ H c S (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_733 A D κ H c S) ec27162_4222_1_642 ec27162_4222_1_1081 (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_152 (ec27162_4222_1_800 A D κ H c S) (ec27162_4222_1_957 A) (ec27162_4222_1_1601 A D κ H c S)) (ec27162_4222_1_1439 A D κ H c S (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_446 A) ec27162_4222_1_679 ec27162_4222_1_764 (ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_320 (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_1223 A D κ H c S) (ec27162_4222_1_1593 A D κ H c S)) (ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_394 (ec27162_4222_1_446 A) (ec27162_4222_1_1304 A D κ H c S) (ec27162_4222_1_1585 A D κ H c S)))

omit g in
theorem ec27162_4222_1_1758 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 1073741823)) ec27162_4222_1_964) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_964 Bool.true (nat_lit 1073741823) (ec27162_4222_1_1749 A D κ H c S)

omit g in
theorem ec27162_4222_1_1767 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_451 A) (ec27162_4222_1_515 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_635 ec27162_4222_1_1078) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1441 A D κ H c S (ec27162_4222_1_451 A) (ec27162_4222_1_515 A) ec27162_4222_1_635 ec27162_4222_1_1078 (ec27162_4222_1_1431 A D κ H c S (ec27162_4222_1_435 A) ec27162_4222_1_617 (nat_lit 65536) (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_83 (ec27162_4222_1_435 A) ec27162_4222_1_692 (ec27162_4222_1_1605 A D κ H c S))) (ec27162_4222_1_1439 A D κ H c S (ec27162_4222_1_409 A) ec27162_4222_1_170 ec27162_4222_1_860 ec27162_4222_1_585 (ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_504 (ec27162_4222_1_409 A) (ec27162_4222_1_1397 A D κ H c S) (ec27162_4222_1_1423 A D κ H c S)) (ec27162_4222_1_1622 A D κ H c S))

omit g in
theorem ec27162_4222_1_1785 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_4222_1_77 A) (ec27162_4222_1_808 A D κ H c S ec27162_4222_1_508) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_786 ec27162_4222_1_984) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1433 A D κ H c S (ec27162_4222_1_77 A) (ec27162_4222_1_808 A D κ H c S ec27162_4222_1_508) ec27162_4222_1_786 ec27162_4222_1_984 (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_421 (ec27162_4222_1_77 A) (ec27162_4222_1_1332 A D κ H c S) (ec27162_4222_1_1578 A D κ H c S)) (ec27162_4222_1_1720 A D κ H c S)

omit g in
theorem ec27162_4222_1_1805 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_486 A D κ H c S) (ec27162_4222_1_555 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_718 ec27162_4222_1_1013) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1441 A D κ H c S (ec27162_4222_1_486 A D κ H c S) (ec27162_4222_1_555 A D κ H c S) ec27162_4222_1_718 ec27162_4222_1_1013 (ec27162_4222_1_1431 A D κ H c S (ec27162_4222_1_466 A D κ H c S) ec27162_4222_1_691 (nat_lit 65536) (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_320 (ec27162_4222_1_466 A D κ H c S) (ec27162_4222_1_1223 A D κ H c S) (ec27162_4222_1_1593 A D κ H c S))) (ec27162_4222_1_1701 A D κ H c S)

omit g in
theorem ec27162_4222_1_1806 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_718 ec27162_4222_1_1013) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1805 A D κ H c S (ec27162_4222_1_696 A D κ H c S)

omit g in
theorem ec27162_4222_1_1816 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_4222_1_1167) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_1167 Bool.true (nat_lit 1638399) (ec27162_4222_1_1806 A D κ H c S)

omit g in
theorem ec27162_4222_1_1822 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (ec27162_4222_1_471 A) (ec27162_4222_1_538 A) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_783 ec27162_4222_1_962) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1441 A D κ H c S (ec27162_4222_1_471 A) (ec27162_4222_1_538 A) ec27162_4222_1_783 ec27162_4222_1_962 (ec27162_4222_1_1431 A D κ H c S (ec27162_4222_1_446 A) ec27162_4222_1_750 (nat_lit 65536) (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_394 (ec27162_4222_1_446 A) (ec27162_4222_1_1304 A D κ H c S) (ec27162_4222_1_1585 A D κ H c S))) (ec27162_4222_1_1734 A D κ H c S)

omit g in
theorem ec27162_4222_1_1833 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1103 ec27162_4222_1_1075) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1103 ec27162_4222_1_1075 Bool.false Bool.false (ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_1092 Bool.false (nat_lit 107374182374) (ec27162_4222_1_1433 A D κ H c S A (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_657 ec27162_4222_1_829 (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_238 A (ec27162_4222_1_1191 A D κ H c S) (ec27162_4222_1_1597 A D κ H c S)) (ec27162_4222_1_1559 A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut_ge A))) (ec27162_4222_1_1676 A D κ H c S)

omit g in
theorem ec27162_4222_1_1838 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_635 ec27162_4222_1_1078) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1767 A D κ H c S (ec27162_4222_1_1589 A D κ H c B K g)

omit g in
theorem ec27162_4222_1_1844 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.mul (Nat.succ (nat_lit 24)) ec27162_4222_1_1188) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_1188 Bool.true (nat_lit 24) (ec27162_4222_1_1838 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1850 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) ec27162_4222_1_1163 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1202 ec27162_4222_1_1163) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1202 ec27162_4222_1_1163 Bool.true Bool.true (ec27162_4222_1_1844 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_1873 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_629 ec27162_4222_1_981) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_629 ec27162_4222_1_981 Bool.true Bool.true (ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_592 Bool.true (nat_lit 1073725436238838021094) (ec27162_4222_1_1441 A D κ H c S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_4222_1_102 (nat_lit 0) ec27162_4222_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_4222_1_1420 A D κ H c S)) (ec27162_4222_1_1617 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec27162_4222_1_1758 A D κ H c S)

omit g in
theorem ec27162_4222_1_1880 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1122 ec27162_4222_1_1180) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1122 ec27162_4222_1_1180 Bool.false Bool.true (ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_1114 Bool.false (nat_lit 107374182399) (ec27162_4222_1_1438 A D κ H c S (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_77 A) ec27162_4222_1_832 ec27162_4222_1_778 (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_478 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_4222_1_1386 A D κ H c S) (ec27162_4222_1_1525 A D κ H c S)) (ec27162_4222_1_1419 A D κ H c S ec27162_4222_1_421 (ec27162_4222_1_77 A) (ec27162_4222_1_1332 A D κ H c S) (ec27162_4222_1_1578 A D κ H c S)) (ec27162_4222_1_53 A))) (ec27162_4222_1_1816 A D κ H c S)

omit g in
theorem ec27162_4222_1_1914 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1099 ec27162_4222_1_1267) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1099 ec27162_4222_1_1267 Bool.false Bool.false (ec27162_4222_1_1430 A D κ H c S ec27162_4222_1_1087 Bool.false (nat_lit 107372543974) (ec27162_4222_1_1433 A D κ H c S ec27162_4222_1_672 A ec27162_4222_1_806 ec27162_4222_1_661 (ec27162_4222_1_1422 A D κ H c S ec27162_4222_1_457 ec27162_4222_1_672 (ec27162_4222_1_1351 A D κ H c S) (ec27162_4222_1_1563 A D κ H c S)) (ec27162_4222_1_1600 A D κ H c S) (ec27162_4222_1_216 A D κ H c B K g))) (ec27162_4222_1_1833 A D κ H c S)

omit g in
theorem ec27162_4222_1_1972 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1065 ec27162_4222_1_1129) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1679 A D κ H c S (ec27162_4222_1_1873 A D κ H c S)

omit g in
theorem ec27162_4222_1_1976 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) ec27162_4222_1_1348 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1285 ec27162_4222_1_1348) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1285 ec27162_4222_1_1348 Bool.true Bool.false (ec27162_4222_1_1972 A D κ H c S)

omit g in
theorem ec27162_4222_1_1988 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1228 ec27162_4222_1_1319) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1699 A D κ H c S (ec27162_4222_1_1880 A D κ H c S)

omit g in
theorem ec27162_4222_1_1998 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) ec27162_4222_1_1451 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1400 ec27162_4222_1_1451) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1400 ec27162_4222_1_1451 Bool.true Bool.true (ec27162_4222_1_1988 A D κ H c S)

omit g in
theorem ec27162_4222_1_2096 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1285 ec27162_4222_1_1348) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1976 A D κ H c S (ec27162_4222_1_1914 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2097 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) ec27162_4222_1_1497 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_1420 A D κ H c S) (Nat.add ec27162_4222_1_1445 ec27162_4222_1_1497) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_4222_1_1437 A D κ H c S ec27162_4222_1_1445 ec27162_4222_1_1497 Bool.true Bool.true (ec27162_4222_1_2096 A D κ H c B K S g)

omit g in
theorem ec27162_4222_1_2181 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_995 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_4222_1_995 A D κ H c S) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_4222_1_995 A D κ H c S) (Nat.add k l) Bool.true :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_4222_1_999 A D κ H c S

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

/-- Low degree per `K` in the glued agreement. -/
def low : ℝ := g.d - 1 / g.C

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

@[reducible] noncomputable def ec74239_1292_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec74239_1292_1_65

@[reducible] noncomputable def ec74239_1292_1_78 :
    Nat :=
  ec74239_1292_1_71 (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_86 :
    Nat :=
  ec74239_1292_1_71 ec74239_1292_1_8

@[reducible] noncomputable def ec74239_1292_1_94 :
    Nat :=
  ec74239_1292_1_71 ec74239_1292_1_20

@[reducible] noncomputable def ec74239_1292_1_99 :
    Nat :=
  ec74239_1292_1_71 ec74239_1292_1_38

@[reducible] noncomputable def ec74239_1292_1_156 :
    Nat :=
  Nat.add ec74239_1292_1_135 ec74239_1292_1_88

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


