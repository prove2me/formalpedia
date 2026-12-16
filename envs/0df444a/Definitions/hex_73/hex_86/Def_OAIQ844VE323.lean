-- Prove2me | Definitions.hex_73.hex_86.Def_OAIQ844VE323
-- name    : OAIQ844VE323
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:29:39.99953+00:00
-- url     : https://prove2.me/theorems/7386c433-b774-5a13-90c7-59d3d2f5cf6c
-- title:
--   Definitions bundle OAIQ844VE323 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 111 declarations of OpenAI's Lean: 13 definitions and 98 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_996`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_296`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_989`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_994`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_996`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_997`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE300`, `OAIQ844VE301`, `OAIQ844VE303`, `OAIQ844VE304` and `OAIQ844VE306` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE337`, `OAIQ844VE340`, `OAIQ844VE341` and `OAIQ844VE342`.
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
import Definitions.hex_e0.hex_42.Def_OAIQ844VE300
import Definitions.hex_76.hex_d2.Def_OAIQ844VE301
import Definitions.hex_15.hex_9b.Def_OAIQ844VE303
import Definitions.hex_19.hex_3f.Def_OAIQ844VE304
import Definitions.hex_d8.hex_a6.Def_OAIQ844VE306

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

/-! ## Single correction -/

/-! ## Correcting -/

omit g [Fact p.Prime] in
theorem ec73929_6895_1_65 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) {D E : Real} {f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_6895_1_39 B K H a) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p))}, @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) D E f → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (Fin (ec73929_6895_1_39 B K H a))) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) (@OAI.NumberTheory.ABC.Witt.wt.{0} (ec73929_6895_1_39 B K H a) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) p) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) D (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.lastWeight p (ec73929_6895_1_39 B K H a)))) f :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.DegreeEnergyBounds.deg (ec73929_6895_1_39 B K H a) p (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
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
@[reducible] noncomputable def ec27162_8072_1_996 :
    Nat :=
  ec27162_8072_1_593 ec27162_8072_1_162

omit g in
theorem ec27162_8072_1_1935 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18114612) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) d t :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)

omit g in
theorem ec27162_8072_1_1945 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K)

omit g in
theorem ec27162_8072_1_1976 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_1936 H K)

omit g in
theorem ec27162_8072_1_2070 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_2055 H K)

omit g in
theorem ec27162_8072_1_2071 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2055 H K)

omit g in
theorem ec27162_8072_1_2348 :
    ∀ (H K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996273705080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_501 d) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 45035996273705080) ec27162_8072_1_501 (ec27162_8072_1_2305 H K)

omit g in
theorem ec27162_8072_1_2462 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685

omit g in
theorem ec27162_8072_1_2468 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632

omit g in
theorem ec27162_8072_1_2599 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_204 (ec27162_8072_1_1344 H K) :=
  fun (H K : Real) ↦ ec27162_8072_1_1935 H K ec27162_8072_1_204 (ec27162_8072_1_769 H K) (ec27162_8072_1_1344 H K) (ec27162_8072_1_1945 H K)

omit g in
theorem ec27162_8072_1_2711 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_36 ec27162_8072_1_745 :=
  fun (H K : Real) ↦ ec27162_8072_1_1935 H K ec27162_8072_1_36 (ec27162_8072_1_943 H K) ec27162_8072_1_745 (ec27162_8072_1_2599 H K)

omit g in
theorem ec27162_8072_1_3493 :
    ∀ (H K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18114612) ec27162_8072_1_368 (ec27162_8072_1_1748 H K) ec27162_8072_1_36 ec27162_8072_1_745 :=
  fun (H K : Real) ↦ ec27162_8072_1_2711 H K

omit g in
theorem ec27162_8072_1_3511 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_1976 H K

omit g in
theorem ec27162_8072_1_3579 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_2071 H K

omit g in
theorem ec27162_8072_1_3583 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_2468 H K

omit g in
theorem ec27162_8072_1_3584 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_2462 H K

omit g in
theorem ec27162_8072_1_3591 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_2070 H K

omit g in
theorem ec27162_8072_1_3742 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3591 H K

omit g in
theorem ec27162_8072_1_3750 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3511 H K

omit g in
theorem ec27162_8072_1_3789 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_3579 H K

omit g in
theorem ec27162_8072_1_3797 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_3584 H K

omit g in
theorem ec27162_8072_1_3865 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_3583 H K

omit g in
theorem ec27162_8072_1_4021 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_3865 H K

omit g in
theorem ec27162_8072_1_4032 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3750 H K

omit g in
theorem ec27162_8072_1_4051 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_3789 H K

omit g in
theorem ec27162_8072_1_4099 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_3797 H K

omit g in
theorem ec27162_8072_1_4123 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_3742 H K

omit g in
theorem ec27162_8072_1_4396 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_4051 H K

omit g in
theorem ec27162_8072_1_4435 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4032 H K

omit g in
theorem ec27162_8072_1_4445 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4123 H K

omit g in
theorem ec27162_8072_1_4509 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_4021 H K

omit g in
theorem ec27162_8072_1_4544 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_4099 H K

omit g in
theorem ec27162_8072_1_4700 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_4509 H K

omit g in
theorem ec27162_8072_1_4707 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_4396 H K

omit g in
theorem ec27162_8072_1_4763 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4445 H K

omit g in
theorem ec27162_8072_1_4787 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4435 H K

omit g in
theorem ec27162_8072_1_4827 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_4544 H K

omit g in
theorem ec27162_8072_1_4998 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_4827 H K

omit g in
theorem ec27162_8072_1_5096 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_4700 H K

omit g in
theorem ec27162_8072_1_5103 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_4707 H K

omit g in
theorem ec27162_8072_1_5105 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4763 H K

omit g in
theorem ec27162_8072_1_5166 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_4787 H K

omit g in
theorem ec27162_8072_1_5347 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5105 H K

omit g in
theorem ec27162_8072_1_5423 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_4998 H K

omit g in
theorem ec27162_8072_1_5437 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_5103 H K

omit g in
theorem ec27162_8072_1_5454 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5166 H K

omit g in
theorem ec27162_8072_1_5465 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_5096 H K

omit g in
theorem ec27162_8072_1_5604 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_5423 H K

omit g in
theorem ec27162_8072_1_5623 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_5465 H K

omit g in
theorem ec27162_8072_1_5653 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_5437 H K

omit g in
theorem ec27162_8072_1_5701 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5454 H K

omit g in
theorem ec27162_8072_1_5763 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5347 H K

omit g in
theorem ec27162_8072_1_6020 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_5623 H K

omit g in
theorem ec27162_8072_1_6063 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_5653 H K

omit g in
theorem ec27162_8072_1_6074 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5701 H K

omit g in
theorem ec27162_8072_1_6082 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_5604 H K

omit g in
theorem ec27162_8072_1_6136 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_5763 H K

omit g in
theorem ec27162_8072_1_6257 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6136 H K

omit g in
theorem ec27162_8072_1_6259 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_6082 H K

omit g in
theorem ec27162_8072_1_6270 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6074 H K

omit g in
theorem ec27162_8072_1_6334 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_6020 H K

omit g in
theorem ec27162_8072_1_6338 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_6063 H K

omit g in
theorem ec27162_8072_1_6398 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6257 H K

omit g in
theorem ec27162_8072_1_6456 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_6334 H K

omit g in
theorem ec27162_8072_1_6505 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6270 H K

omit g in
theorem ec27162_8072_1_6511 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_6338 H K

omit g in
theorem ec27162_8072_1_6527 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_6259 H K

omit g in
theorem ec27162_8072_1_6654 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_6511 H K

omit g in
theorem ec27162_8072_1_6663 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_6456 H K

omit g in
theorem ec27162_8072_1_6686 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6505 H K

omit g in
theorem ec27162_8072_1_6690 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_6527 H K

omit g in
theorem ec27162_8072_1_6693 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6398 H K

omit g in
theorem ec27162_8072_1_6794 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_6654 H K

omit g in
theorem ec27162_8072_1_6805 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_6690 H K

omit g in
theorem ec27162_8072_1_6843 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6693 H K

omit g in
theorem ec27162_8072_1_6886 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6686 H K

omit g in
theorem ec27162_8072_1_6894 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_6663 H K

omit g in
theorem ec27162_8072_1_6968 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_6794 H K

omit g in
theorem ec27162_8072_1_7028 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_6805 H K

omit g in
theorem ec27162_8072_1_7062 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_1936 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6886 H K

omit g in
theorem ec27162_8072_1_7085 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_6843 H K

omit g in
theorem ec27162_8072_1_7101 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_6894 H K

omit g in
theorem ec27162_8072_1_7186 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_7028 H K

omit g in
theorem ec27162_8072_1_7198 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_7101 H K

omit g in
theorem ec27162_8072_1_7208 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_6968 H K

omit g in
theorem ec27162_8072_1_7276 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7085 H K

omit g in
theorem ec27162_8072_1_7363 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_7186 H K

omit g in
theorem ec27162_8072_1_7393 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_7198 H K

omit g in
theorem ec27162_8072_1_7456 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_7208 H K

omit g in
theorem ec27162_8072_1_7467 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7276 H K

omit g in
theorem ec27162_8072_1_7606 :
    ∀ (H K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2055 H K) (Nat.mul (Nat.succ n) k) s :=
  fun (H K : Real) ↦ ec27162_8072_1_7456 H K

omit g in
theorem ec27162_8072_1_7609 :
    ∀ (H K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2055 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (H K : Real) ↦ ec27162_8072_1_7467 H K

omit g in
theorem ec27162_8072_1_7611 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) ec27162_8072_1_276 ec27162_8072_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2350 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_685) :=
  fun (H K : Real) ↦ ec27162_8072_1_7363 H K

omit g in
theorem ec27162_8072_1_7614 :
    ∀ (H K : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) ec27162_8072_1_276 ec27162_8072_1_632 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2355 H K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_632) :=
  fun (H K : Real) ↦ ec27162_8072_1_7393 H K

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec24948_4418_1_1123 :
    Nat :=
  Nat.add ec24948_4418_1_866 ec24948_4418_1_876

@[reducible] noncomputable def ec24948_5651_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_148

@[reducible] noncomputable def ec24948_5651_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_163

@[reducible] noncomputable def ec24948_5651_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_196

@[reducible] noncomputable def ec24948_5651_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_183

@[reducible] noncomputable def ec24948_5651_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_271

@[reducible] noncomputable def ec24948_5651_1_989 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_271) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_271 (ec24948_5651_1_123 T) (ec24948_5651_1_977 g T)

@[reducible] noncomputable def ec24948_5651_1_994 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_252 (ec24948_5651_1_621 g) (ec24948_5651_1_959 g T)

@[reducible] noncomputable def ec24948_5651_1_996 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_196) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec24948_5651_1_196 (ec24948_5651_1_681 g T) (ec24948_5651_1_951 g T)

@[reducible] noncomputable def ec24948_5651_1_997 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_183) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec24948_5651_1_183 (ec24948_5651_1_681 g T) (ec24948_5651_1_953 g T)

@[reducible] noncomputable def ec24948_5651_1_1001 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_284) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_284 (ec24948_5651_1_123 T) (ec24948_5651_1_994 g T)

@[reducible] noncomputable def ec24948_5651_1_1002 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_296) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_296 (ec24948_5651_1_334 g) (ec24948_5651_1_989 g T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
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

theorem ec74239_1547_1_348 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297 ec74239_1547_1_71 ec74239_1547_1_297 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec74239_1547_1_71 ec74239_1547_1_297

theorem ec74239_1547_1_356 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_351 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec74239_1547_1_351 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec74239_1547_1_351

theorem ec74239_1547_1_357 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_351 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec74239_1547_1_351

theorem ec74239_1547_1_360 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec74239_1547_1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec74239_1547_1_351

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


