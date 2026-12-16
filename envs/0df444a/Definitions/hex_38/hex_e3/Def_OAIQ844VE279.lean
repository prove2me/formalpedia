-- Prove2me | Definitions.hex_38.hex_e3.Def_OAIQ844VE279
-- name    : OAIQ844VE279
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:51:56.868121+00:00
-- url     : https://prove2.me/theorems/38e35c01-7418-5dcc-a229-32a98ae0a130
-- title:
--   Definitions bundle OAIQ844VE279 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 61 declarations of OpenAI's Lean: 9 definitions and 52 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_101`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_44`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_53`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1046`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1048`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_7006_1_1349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_261`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_261`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE264`, `OAIQ844VE265`, `OAIQ844VE266`, `OAIQ844VE267` and `OAIQ844VE268` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE291`, `OAIQ844VE292`, `OAIQ844VE293`, `OAIQ844VE294` and `OAIQ844VE296`.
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6c.hex_fb.Def_OAIQ844VE264
import Definitions.hex_3a.hex_e2.Def_OAIQ844VE265
import Definitions.hex_3f.hex_b4.Def_OAIQ844VE266
import Definitions.hex_c9.hex_a0.Def_OAIQ844VE267
import Definitions.hex_6b.hex_c9.Def_OAIQ844VE268

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_44 :
    Nat :=
  ec73929_4268_1_36 (nat_lit 1)

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_53 :
    Nat :=
  ec73929_4268_1_36 ec73929_4268_1_6

omit hf g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_4268_1_101 :
    Nat :=
  Nat.add ec73929_4268_1_51 ec73929_4268_1_53

end

/-! ## Single correction -/

omit g [Fact p.Prime] in
theorem ec73929_5836_1_637 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) {p_1 : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0) → Prop} (w : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)), p_1 w → @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) (ec73929_5836_1_66 B K H a) (ZMod p) (ec73929_5836_1_103 p ec_h0)) p_1 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (p : Nat) (ec_h0 : Fact (Nat.Prime p)) ↦ @ec73929_5836_1_567 B K H a p ec_h0

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec27162_7006_1_1046 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_1025

omit g in
@[reducible] noncomputable def ec27162_7006_1_1048 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_1025

omit g in
@[reducible] noncomputable def ec27162_7006_1_1349 :
    Nat :=
  ec27162_7006_1_1048 ec27162_7006_1_763

omit g in
theorem ec27162_7006_1_1960 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec27162_7006_1_1527 A D κ H c B K S) (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1892 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2047 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S) ec27162_7006_1_117 (ec27162_7006_1_1791 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1830 A D κ H c B K S ec27162_7006_1_117 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1791 A D κ H c B K S) (ec27162_7006_1_1832 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2075 :
    ∀ (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1342 B K) (Nat.add ec27162_7006_1_368 ec27162_7006_1_356) Bool.false :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_1342 B K) (ec27162_7006_1_313 B K) (ec27162_7006_1_1003 B K) ec27162_7006_1_368 ec27162_7006_1_356 (ec27162_7006_1_1340 B K ec27162_7006_1_53 (ec27162_7006_1_313 B K) (ec27162_7006_1_1058 B K) (ec27162_7006_1_1339 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_1342 B K) (ec27162_7006_1_979 B K) ec27162_7006_1_217 (nat_lit 10) (ec27162_7006_1_1343 B K (nat_lit 1) (ec27162_7006_1_979 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec27162_7006_1_1775 B K))) (ec27162_7006_1_1589 B K)

omit g in
theorem ec27162_7006_1_2103 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1710 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1710 ec27162_7006_1_1460) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1710 ec27162_7006_1_1460 Bool.false Bool.false

omit g in
theorem ec27162_7006_1_2121 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S) ec27162_7006_1_27 (ec27162_7006_1_1574 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1830 A D κ H c B K S ec27162_7006_1_27 (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1574 A D κ H c B K S) (ec27162_7006_1_2047 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2123 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1481 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1836 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1481 ec27162_7006_1_1836) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1481 ec27162_7006_1_1836 Bool.true Bool.false

omit g in
theorem ec27162_7006_1_2127 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_702 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) (Nat.add (nat_lit 0) ec27162_7006_1_529) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_1829 A D κ H c B K S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_702 A D κ H c S) (nat_lit 0) ec27162_7006_1_529 (ec27162_7006_1_1835 A D κ H c B K S) (ec27162_7006_1_1831 A D κ H c B K S ec27162_7006_1_117 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1791 A D κ H c B K S) (ec27162_7006_1_1832 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2134 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1911 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1953 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1911 ec27162_7006_1_1953) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_1911 ec27162_7006_1_1953 Bool.true Bool.false

omit g in
theorem ec27162_7006_1_2153 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S)) (Nat.add ec27162_7006_1_588 ec27162_7006_1_1161) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1550 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_358 (ec27162_7006_1_1822 A D κ H c B K S) (Nat.add ec27162_7006_1_588 ec27162_7006_1_1161) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1550 A D κ H c B K S) (nat_lit 0) ec27162_7006_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_1829 A D κ H c B K S)) (ec27162_7006_1_1833 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_1550 A D κ H c B K S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_7006_1_2121 A D κ H c B K S)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_7006_1_2155 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (Nat.add ec27162_7006_1_2061 ec27162_7006_1_2043) Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 60) ec27162_7006_1_887 (Nat.add ec27162_7006_1_2061 ec27162_7006_1_2043)) Bool.true → False :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S) (Nat.add ec27162_7006_1_2061 ec27162_7006_1_2043)

omit g in
theorem ec27162_7006_1_2156 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_2061 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_2043 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_2061 ec27162_7006_1_2043) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2071 A D κ H c B K S ec27162_7006_1_2061 ec27162_7006_1_2043 Bool.true Bool.false

omit g in
theorem ec27162_7006_1_2176 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1520 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) (Nat.add ec27162_7006_1_812 ec27162_7006_1_301) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_1829 A D κ H c B K S) (ec27162_7006_1_1520 A D κ H c B K S) (ec27162_7006_1_1550 A D κ H c B K S) ec27162_7006_1_812 ec27162_7006_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_1829 A D κ H c B K S) (ec27162_7006_1_1449 H B K) (ec27162_7006_1_702 A D κ H c S) ec27162_7006_1_465 ec27162_7006_1_573 (ec27162_7006_1_1833 A D κ H c B K S ec27162_7006_1_27 (ec27162_7006_1_1449 H B K) (ec27162_7006_1_1574 A D κ H c B K S) (ec27162_7006_1_2047 A D κ H c B K S)) (ec27162_7006_1_1833 A D κ H c B K S ec27162_7006_1_117 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1791 A D κ H c B K S) (ec27162_7006_1_1832 A D κ H c B K S))) (ec27162_7006_1_1831 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_1550 A D κ H c B K S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_7006_1_2121 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2871 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) ec27162_7006_1_8 ec27162_7006_1_415 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1590 A D κ H c S

omit g in
theorem ec27162_7006_1_2872 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE ec27162_7006_1_287 (ec27162_7006_1_702 A D κ H c S) → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_702 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1038 A D κ H c S

omit g in
theorem ec27162_7006_1_2873 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_223 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1245 A D κ H c S

omit g in
theorem ec27162_7006_1_2875 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1000 A D κ H c S

omit g in
theorem ec27162_7006_1_2877 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_997 A D κ H c S

omit g in
theorem ec27162_7006_1_2878 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) (Nat.add ec27162_7006_1_573 (nat_lit 0)) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1913 A D κ H c S

omit g in
theorem ec27162_7006_1_2879 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1904 A D κ H c S

omit g in
theorem ec27162_7006_1_2880 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) (ec27162_7006_1_662 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 ec27162_7006_1_27) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1862 A D κ H c S

omit g in
theorem ec27162_7006_1_2881 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1249 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1273 A D κ H c S

omit g in
theorem ec27162_7006_1_2883 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1004 A D κ H c S

omit g in
theorem ec27162_7006_1_2885 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) ec27162_7006_1_621 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) (Nat.add ec27162_7006_1_621 l) (Bool.or s t) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1399 A D κ H c S

omit g in
theorem ec27162_7006_1_2889 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1550 A D κ H c B K S) → @LE.le.{0} Real Real.instLE (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1527 A D κ H c B K S) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1812 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2890 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) ec27162_7006_1_603 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) ec27162_7006_1_943 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) (Nat.add ec27162_7006_1_603 ec27162_7006_1_943) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1889 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2892 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_702 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) (Nat.add (nat_lit 0) ec27162_7006_1_529) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2127 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2895 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1481 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1836 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1481 ec27162_7006_1_1836) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2123 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2896 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 60) ec27162_7006_1_887 (ec27162_7006_1_2058 A D κ H c B K S)) (Nat.add ec27162_7006_1_2061 ec27162_7006_1_2043) Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 60) ec27162_7006_1_887 (Nat.add ec27162_7006_1_2061 ec27162_7006_1_2043)) Bool.true → False :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2155 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2898 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1710 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1710 ec27162_7006_1_1460) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2103 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2899 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1520 A D κ H c B K S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1829 A D κ H c B K S) (Nat.add ec27162_7006_1_812 ec27162_7006_1_301) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2176 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2900 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1550 A D κ H c B K S) (ec27162_7006_1_1527 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1960 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2901 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1522 A D κ H c B K S) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_102 H) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1561 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2902 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1522 A D κ H c B K S) (ec27162_7006_1_102 H))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1522 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_102 H))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1595 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2903 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1911 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_1953 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_1911 ec27162_7006_1_1953) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2134 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2905 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_2061 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) ec27162_7006_1_2043 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2064 A D κ H c B K S) (Nat.add ec27162_7006_1_2061 ec27162_7006_1_2043) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2156 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2909 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1822 A D κ H c B K S)) (Nat.add ec27162_7006_1_588 ec27162_7006_1_1161) Bool.true → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_1550 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2153 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2910 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1437 H B K) (ec27162_7006_1_662 A D κ H c S)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1437 H B K) (ec27162_7006_1_662 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1437 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_662 A D κ H c S)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1437 H B K) (ec27162_7006_1_662 A D κ H c S)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1437 H B K) (ec27162_7006_1_662 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1437 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_662 A D κ H c S)))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_1534 A D κ H c B K S

omit g in
theorem ec27162_7006_1_2916 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27162_7006_1_1593 A D κ H c B K S) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1593 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_871 B)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec27162_7006_1_1593 A D κ H c B K S) (ec27162_7006_1_871 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec27162_7006_1_868 B) (ec27162_7006_1_1582 A D κ H c B K S) h)

omit g in
theorem ec27162_7006_1_2917 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_223 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2873 A D κ H c S

omit g in
theorem ec27162_7006_1_2919 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2877 A D κ H c S

omit g in
theorem ec27162_7006_1_2921 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) (Nat.add ec27162_7006_1_573 (nat_lit 0)) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2878 A D κ H c S

omit g in
theorem ec27162_7006_1_2923 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) (ec27162_7006_1_662 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 ec27162_7006_1_27) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2880 A D κ H c S

omit g in
theorem ec27162_7006_1_2925 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_7006_1_223 (ec27162_7006_1_1115 A D κ H c S)) ec27162_7006_1_157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_223 (nat_lit 1)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2879 A D κ H c S

omit g in
theorem ec27162_7006_1_2926 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_7006_1_131 d) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2875 A D κ H c S

omit g in
theorem ec27162_7006_1_2927 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) ec27162_7006_1_621 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) (Nat.add ec27162_7006_1_621 l) (Bool.or s t) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2885 A D κ H c S

omit g in
theorem ec27162_7006_1_2928 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_1249 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2881 A D κ H c S

omit g in
theorem ec27162_7006_1_2929 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2883 A D κ H c S

omit g in
theorem ec27162_7006_1_2930 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec27162_7006_1_131 (ec27162_7006_1_925 A D κ H c S) ec27162_7006_1_8 ec27162_7006_1_415 :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2871 A D κ H c S

omit g in
theorem ec27162_7006_1_2931 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1249 A D κ H c S) (Nat.add ec27162_7006_1_734 ec27162_7006_1_529) Bool.false :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271) ↦ ec27162_7006_1_1274 A D κ H c S (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_2924 A D κ H c S) ec27162_7006_1_157) ec27162_7006_1_271 ec27162_7006_1_734 ec27162_7006_1_529 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_2920 A D κ H c S) (ec27162_7006_1_2924 A D κ H c S) ec27162_7006_1_157 ec27162_7006_1_465 ec27162_7006_1_340 (ec27162_7006_1_2917 A D κ H c S ec27162_7006_1_27 (ec27162_7006_1_2924 A D κ H c S) ec27162_7006_1_457 (ec27162_7006_1_1730 A D κ H c S)) (ec27162_7006_1_2917 A D κ H c S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec27162_7006_1_1856 A D κ H c S))) (ec27162_7006_1_1255 A D κ H c S ec27162_7006_1_117 ec27162_7006_1_271 (ec27162_7006_1_917 A D κ H c S) (ec27162_7006_1_1242 A D κ H c S)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Asym.intNEq (ec27162_7006_1_2870 A D κ H c S) ec27162_7006_1_135 (ec27162_7006_1_251 A D κ H c S)).1 h)

omit g in
theorem ec27162_7006_1_2932 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271 → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27162_7006_1_1437 H B K) (ec27162_7006_1_662 A D κ H c S))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1437 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_662 A D κ H c S))) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271) ↦ (ec27162_7006_1_2910 A D κ H c B K S).2 ((ec27162_7006_1_1505 A D κ H c B K S).1 (ec27162_7006_1_2869 H B K) (ec27162_7006_1_358 (ec27162_7006_1_2918 A D κ H c S) (ec27162_7006_1_644 ec27162_7006_1_1095) (ec27162_7006_1_2924 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_402 (nat_lit 0) (ec27162_7006_1_2923 A D κ H c S) (ec27162_7006_1_2928 A D κ H c S) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_7006_1_2927 A D κ H c S ec27162_7006_1_1095 Bool.false Bool.true (ec27162_7006_1_2921 A D κ H c S) (ec27162_7006_1_1281 A D κ H c S ec27162_7006_1_440 ec27162_7006_1_935 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_7006_1_2920 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_301 (ec27162_7006_1_2928 A D κ H c S) (ec27162_7006_1_2925 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec27162_7006_1_2931 A D κ H c S h)))))

omit g in
theorem ec27162_7006_1_2933 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec27162_7006_1_157) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_2924 A D κ H c S)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_2876 A D κ H c S) ec27162_7006_1_271) ↦ ec27162_7006_1_23 Bool.true (nat_lit 0) (nat_lit 0) ec27162_7006_1_157 (ec27162_7006_1_2924 A D κ H c S) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec27162_7006_1_250 (ec27162_7006_1_925 A D κ H c S) (ec27162_7006_1_391 ec27162_7006_1_187) ec27162_7006_1_157 (ec27162_7006_1_683 A D κ H c S) ec27162_7006_1_219 ec27162_7006_1_298 (ec27162_7006_1_2926 A D κ H c S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec27162_7006_1_2930 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_7006_1_2922 A D κ H c S) (ec27162_7006_1_2924 A D κ H c S) ec27162_7006_1_298 (ec27162_7006_1_2926 A D κ H c S ec27162_7006_1_8 (ec27162_7006_1_2924 A D κ H c S) ec27162_7006_1_415 (ec27162_7006_1_2929 A D κ H c S))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_2922 A D κ H c S) (ec27162_7006_1_2924 A D κ H c S) ec27162_7006_1_206 ec27162_7006_1_378 ec27162_7006_1_187 (ec27162_7006_1_2919 A D κ H c S ec27162_7006_1_8 (ec27162_7006_1_2924 A D κ H c S) ec27162_7006_1_415 (ec27162_7006_1_2929 A D κ H c S)) (ec27162_7006_1_2919 A D κ H c S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec27162_7006_1_2930 A D κ H c S)) (ec27162_7006_1_381 (ec27162_7006_1_2918 A D κ H c S) (ec27162_7006_1_644 ec27162_7006_1_935) (ec27162_7006_1_2924 A D κ H c S) ec27162_7006_1_206 ec27162_7006_1_402 ec27162_7006_1_301 (ec27162_7006_1_2923 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_7006_1_2920 A D κ H c S) ec27162_7006_1_157 ec27162_7006_1_301 (ec27162_7006_1_2925 A D κ H c S)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec27162_7006_1_2927 A D κ H c S ec27162_7006_1_935 Bool.false Bool.false (ec27162_7006_1_2921 A D κ H c S) (ec27162_7006_1_2931 A D κ H c S h)))))

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

@[reducible] noncomputable def ec4053_686_1_261 :
    Nat :=
  Nat.mul (nat_lit 64) ec4053_686_1_240

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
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

@[reducible] noncomputable def ec74239_1547_1_195 :
    Nat :=
  ec74239_1547_1_138 ec74239_1547_1_2

@[reducible] noncomputable def ec74239_1547_1_261 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8295480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8295480) ec74239_1547_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8295480) ec74239_1547_1_2 ec74239_1547_1_100 ec74239_1547_1_155

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


