-- Prove2me | Definitions.hex_09.hex_26.Def_OAIQ844VE376
-- name    : OAIQ844VE376
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:31:00.592487+00:00
-- url     : https://prove2.me/theorems/0926e387-d895-55a4-8244-8e59c31aa405
-- title:
--   Definitions bundle OAIQ844VE376 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 72 declarations of OpenAI's Lean: 49 definitions and 23 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec73929_4268_1_124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5300`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5341`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5364`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5374`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5376`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5379`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5414`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5417`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5441`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5453`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5463`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5475`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5482`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5484`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5485`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5486`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5489`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5491`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5503`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5506`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5517`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5525`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5528`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5531`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5532`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5535`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5539`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5541`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5549`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5550`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5551`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5552`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5553`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5554`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5555`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5556`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5557`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5558`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5560` and 9 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeCongruences.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE368`, `OAIQ844VE369`, `OAIQ844VE370` and `OAIQ844VE371` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE382`, `OAIQ844VE385`, `OAIQ844VE386` and `OAIQ844VE397`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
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
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_d4.hex_df.Def_OAIQ844VE368
import Definitions.hex_40.hex_6d.Def_OAIQ844VE369
import Definitions.hex_5a.hex_90.Def_OAIQ844VE370
import Definitions.hex_18.hex_b3.Def_OAIQ844VE371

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
@[reducible] noncomputable def ec73929_4268_1_124 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) ec73929_4268_1_122 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec73929_4268_1_122) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec73929_4268_1_122

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
theorem ec27162_8072_1_3384 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2769 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2580 ec27162_8072_1_2769) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2580 ec27162_8072_1_2769 Bool.true Bool.true (ec27162_8072_1_3383 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3454 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2580 ec27162_8072_1_2769) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3384 A D κ H c B K S g (ec27162_8072_1_3393 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3455 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2881 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2841 ec27162_8072_1_2881) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2841 ec27162_8072_1_2881 Bool.true Bool.false (ec27162_8072_1_3454 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3456 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2841 ec27162_8072_1_2881) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3455 A D κ H c B K S g (ec27162_8072_1_3453 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3457 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2953 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2915 ec27162_8072_1_2953) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2915 ec27162_8072_1_2953 Bool.true Bool.true (ec27162_8072_1_3456 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3464 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) (ec27162_8072_1_2539 A D κ H c B S) (ec27162_8072_1_793 H c)) → False :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) (ec27162_8072_1_2539 A D κ H c B S) (ec27162_8072_1_793 H c))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) (Nat.add ec27162_8072_1_2885 ec27162_8072_1_2931) (ec27162_8072_1_3387 H c B (ec27162_8072_1_3326 A D κ H c B K g (ec27162_8072_1_3299 A D κ H c B K g (ec27162_8072_1_3212 A D κ H c B K g (ec27162_8072_1_2853 H c B ec27162_8072_1_2533 Bool.false (nat_lit 6399) (ec27162_8072_1_3225 H c B (ec27162_8072_1_252 (ec27162_8072_1_789 H c) (ec27162_8072_1_1486 H B) (ec27162_8072_1_2104 A D κ H c B K g) (ec27162_8072_1_3247 A D κ H c B S (ec27162_8072_1_3457 A D κ H c B K S g (ec27162_8072_1_3460 A D κ H c B S ec27162_8072_1_2895 ec27162_8072_1_2937 Bool.false Bool.true (ec27162_8072_1_3283 A D κ H c B S (ec27162_8072_1_3297 A D κ H c B S (ec27162_8072_1_3298 A D κ H c B K S g (ec27162_8072_1_3462 A D κ H c B S ec27162_8072_1_2498 Bool.false (nat_lit 1638399) (ec27162_8072_1_3300 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27162_8072_1_3458 H c) (ec27162_8072_1_3461 A D κ H c B S) (ec27162_8072_1_3463 A D κ H c B S h) (ec27162_8072_1_3459 H c))))))) (ec27162_8072_1_3395 A D κ H c B K S g (ec27162_8072_1_3460 A D κ H c B S ec27162_8072_1_2669 ec27162_8072_1_2826 Bool.false Bool.true (ec27162_8072_1_3462 A D κ H c B S ec27162_8072_1_2662 Bool.false (nat_lit 1638399) (ec27162_8072_1_3328 A D κ H c B S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27162_8072_1_2016 A D κ H c S) (ec27162_8072_1_2068 H B)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_3458 H c) (ec27162_8072_1_3461 A D κ H c B S) (ec27162_8072_1_3459 H c) (ec27162_8072_1_3463 A D κ H c B S h))))) (ec27162_8072_1_3389 A D κ H c B K S g))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_8072_1_3465 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) (ec27162_8072_1_2539 A D κ H c B S) (ec27162_8072_1_793 H c) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Classical.byContradiction (@LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) (ec27162_8072_1_2539 A D κ H c B S) (ec27162_8072_1_793 H c)) (ec27162_8072_1_3464 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_4364 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add ec27162_8072_1_2445 ec27162_8072_1_2768) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2445 ec27162_8072_1_2768 Bool.false Bool.false (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2437 Bool.false (nat_lit 4259839999999998) (ec27162_8072_1_4313 A D κ H c B K S T ec27162_8072_1_388 ec27162_8072_1_1493 ec27162_8072_1_1784 ec27162_8072_1_1995 (ec27162_8072_1_4310 A D κ H c B K S T ec27162_8072_1_276 ec27162_8072_1_1737 (nat_lit 10000000000) (ec27162_8072_1_4305 A D κ H c B K S T (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 170393600068157400646144396)) (ec27162_8072_1_4362 A D κ H c B K S T))) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_902 ec27162_8072_1_1493 (ec27162_8072_1_2304 B) (ec27162_8072_1_4354 A D κ H c B K S T)) ec27162_8072_1_2159)) (ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2574 ec27162_8072_1_2620 Bool.false Bool.false (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2564 Bool.false (nat_lit 6553599) (ec27162_8072_1_4313 A D κ H c B K S T (ec27162_8072_1_4053 H T) (ec27162_8072_1_4190 H T) ec27162_8072_1_2157 ec27162_8072_1_2131 (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_1287 (ec27162_8072_1_4053 H T) (ec27162_8072_1_4250 H B K T) (ec27162_8072_1_4346 A D κ H c B K S T)) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_1259 (ec27162_8072_1_4190 H T) (ec27162_8072_1_4154 H B K) (ec27162_8072_1_4348 A D κ H c B K S T)) (ec27162_8072_1_4141 H T).2)) (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2615 Bool.false (nat_lit 6553599) (ec27162_8072_1_4314 A D κ H c B K S T (ec27162_8072_1_4108 H B) (ec27162_8072_1_4073 H B) ec27162_8072_1_2217 ec27162_8072_1_2283 (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_1423 (ec27162_8072_1_4108 H B) (ec27162_8072_1_4287 A D κ H c B K S T) (ec27162_8072_1_4343 A D κ H c B K S T)) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_1561 (ec27162_8072_1_4073 H B) (ec27162_8072_1_4294 A D κ H c B K S T) (ec27162_8072_1_4329 A D κ H c B K S T)) (ec27162_8072_1_1554 H B))))

omit g in
theorem ec27162_8072_1_4365 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) ec27162_8072_1_2832 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add ec27162_8072_1_2829 ec27162_8072_1_2832) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2829 ec27162_8072_1_2832 Bool.false Bool.false (ec27162_8072_1_4364 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4368 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add ec27162_8072_1_2484 ec27162_8072_1_2742) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (T : Real) ↦ ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2484 ec27162_8072_1_2742 Bool.false Bool.false (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2467 Bool.false (nat_lit 4259839999999998) (ec27162_8072_1_4307 A D κ H c B K S T ec27162_8072_1_1493 B ec27162_8072_1_2006 ec27162_8072_1_1921 (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_902 ec27162_8072_1_1493 (ec27162_8072_1_2304 B) (ec27162_8072_1_4354 A D κ H c B K S T)) (ec27162_8072_1_4358 A D κ H c B K S T) (ec27162_8072_1_923 A D κ H c B K g))) (ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2504 ec27162_8072_1_2553 Bool.false Bool.false (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2497 Bool.false (nat_lit 4259839999999999) (ec27162_8072_1_4307 A D κ H c B K S T B K ec27162_8072_1_1905 ec27162_8072_1_2089 (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_528 B (ec27162_8072_1_1989 B) (ec27162_8072_1_4356 A D κ H c B K S T)) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_1168 K (ec27162_8072_1_2674 B) (ec27162_8072_1_4350 A D κ H c B K S T)) (ec27162_8072_1_822 A D κ H c B K g))) (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2548 Bool.false (nat_lit 4259839999999999) (ec27162_8072_1_4307 A D κ H c B K S T K H ec27162_8072_1_2090 ec27162_8072_1_2108 (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_1168 K (ec27162_8072_1_2674 B) (ec27162_8072_1_4350 A D κ H c B K S T)) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_1215 H (ec27162_8072_1_4107 B K) (ec27162_8072_1_4349 A D κ H c B K S T)) (ec27162_8072_1_827 A D κ H c B K g))))

omit g in
theorem ec27162_8072_1_4369 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add ec27162_8072_1_2655 ec27162_8072_1_2724) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2655 ec27162_8072_1_2724 Bool.false Bool.false (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2653 Bool.false (nat_lit 6553599) (ec27162_8072_1_4314 A D κ H c B K S T ec27162_8072_1_135 ec27162_8072_1_702 ec27162_8072_1_1975 ec27162_8072_1_2511 (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_748 ec27162_8072_1_135 (ec27162_8072_1_2113 B) (ec27162_8072_1_4355 A D κ H c B K S T)) (ec27162_8072_1_4311 A D κ H c B K S T ec27162_8072_1_281 ec27162_8072_1_144 ec27162_8072_1_2049 ec27162_8072_1_2042 (ec27162_8072_1_4306 A D κ H c B K S T ec27162_8072_1_137 ec27162_8072_1_2023 (nat_lit 2) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_952 ec27162_8072_1_137 (ec27162_8072_1_2544 B) (ec27162_8072_1_4353 A D κ H c B K S T))) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_1037 ec27162_8072_1_144 (ec27162_8072_1_2592 B) (ec27162_8072_1_4352 A D κ H c B K S T))) ec27162_8072_1_786)) (ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2469 ec27162_8072_1_2538 Bool.false Bool.false (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2449 Bool.false (nat_lit 13107199) (ec27162_8072_1_4314 A D κ H c B K S T ec27162_8072_1_137 ec27162_8072_1_1179 ec27162_8072_1_2024 ec27162_8072_1_1818 (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_952 ec27162_8072_1_137 (ec27162_8072_1_2544 B) (ec27162_8072_1_4353 A D κ H c B K S T)) (ec27162_8072_1_4361 A D κ H c B K S T) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2521 Bool.false (nat_lit 6553599) (ec27162_8072_1_4314 A D κ H c B K S T ec27162_8072_1_144 ec27162_8072_1_247 ec27162_8072_1_2050 ec27162_8072_1_2095 (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_1037 ec27162_8072_1_144 (ec27162_8072_1_2592 B) (ec27162_8072_1_4352 A D κ H c B K S T)) (ec27162_8072_1_4306 A D κ H c B K S T ec27162_8072_1_147 ec27162_8072_1_2064 (nat_lit 2) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_1115 ec27162_8072_1_147 (ec27162_8072_1_2639 B) (ec27162_8072_1_4351 A D κ H c B K S T))) ec27162_8072_1_431)))

omit g in
theorem ec27162_8072_1_4370 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) ec27162_8072_1_2865 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add ec27162_8072_1_2833 ec27162_8072_1_2865) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2833 ec27162_8072_1_2865 Bool.false Bool.false (ec27162_8072_1_4369 A D κ H c B K S T)

omit g in
theorem ec27162_8072_1_4371 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add ec27162_8072_1_2829 ec27162_8072_1_2832) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_4365 A D κ H c B K S T (ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2634 ec27162_8072_1_2740 Bool.false Bool.false (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2627 Bool.false (nat_lit 6553599) (ec27162_8072_1_4314 A D κ H c B K S T (ec27162_8072_1_4063 H c) (ec27162_8072_1_3957 H c) ec27162_8072_1_2256 ec27162_8072_1_2299 (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_1518 (ec27162_8072_1_4063 H c) (ec27162_8072_1_4292 A D κ H c B K S T) (ec27162_8072_1_4336 A D κ H c B K S T)) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_1626 (ec27162_8072_1_3957 H c) (ec27162_8072_1_4295 A D κ H c B K S T) (ec27162_8072_1_4323 A D κ H c B K S T)) (ec27162_8072_1_798 H c))) (ec27162_8072_1_4308 A D κ H c B K S T ec27162_8072_1_2568 ec27162_8072_1_2453 Bool.false Bool.false (ec27162_8072_1_4314 A D κ H c B K S T (ec27162_8072_1_1400 B) B ec27162_8072_1_2314 ec27162_8072_1_1921 (ec27162_8072_1_4310 A D κ H c B K S T (ec27162_8072_1_1343 B) ec27162_8072_1_2309 (nat_lit 100) (ec27162_8072_1_4305 A D κ H c B K S T ec27162_8072_1_1649 (ec27162_8072_1_1343 B) (ec27162_8072_1_4297 A D κ H c B K S T) (ec27162_8072_1_4319 A D κ H c B K S T))) (ec27162_8072_1_4358 A D κ H c B K S T) (ec27162_8072_1_2289 B)) (ec27162_8072_1_4309 A D κ H c B K S T ec27162_8072_1_2442 Bool.false (nat_lit 6553599) (ec27162_8072_1_4313 A D κ H c B K S T ec27162_8072_1_203 ec27162_8072_1_151 ec27162_8072_1_1961 ec27162_8072_1_1844 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_8072_1_4304 A D κ H c B K S T) ec27162_8072_1_135 ec27162_8072_1_1961 (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_748 ec27162_8072_1_135 (ec27162_8072_1_2113 B) (ec27162_8072_1_4355 A D κ H c B K S T))) (ec27162_8072_1_4301 A D κ H c B K S T ec27162_8072_1_318 ec27162_8072_1_151 (ec27162_8072_1_1690 B) (ec27162_8072_1_4357 A D κ H c B K S T)) ec27162_8072_1_85))))

omit g in
theorem ec27162_8072_1_4756 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ ec27162_8072_1_4432 B T

omit g in
theorem ec27162_8072_1_4973 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) (f : Real → Prop), @Eq.{1} Real (ec27162_8072_1_4239 A D κ H c S θ L) (ec27162_8072_1_4134 H T) → @Eq.{1} Prop (f (ec27162_8072_1_4239 A D κ H c S θ L)) (f (ec27162_8072_1_4134 H T)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) ↦ ec27162_8072_1_4664 A D κ H c S θ L T

omit g in
theorem ec27162_8072_1_5053 :
    ∀ (B T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_547 d) :=
  fun (B T : Real) ↦ ec27162_8072_1_4756 B T

omit g in
theorem ec27162_8072_1_5168 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_212 (ec27162_8072_1_1616 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_4819 B T

omit g in
theorem ec27162_8072_1_5193 :
    ∀ (H c B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4255844) ec27162_8072_1_1520 (ec27162_8072_1_4269 H c B T) ec27162_8072_1_1333 (ec27162_8072_1_4261 H c B T) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_4887 H c B T

omit g in
theorem ec27162_8072_1_5243 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ A D κ H c S i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A H)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_4939 A D κ H c S

omit g in
theorem ec27162_8072_1_5284 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) (f : Real → Prop), @Eq.{1} Real (ec27162_8072_1_4239 A D κ H c S θ L) (ec27162_8072_1_4134 H T) → @Eq.{1} Prop (f (ec27162_8072_1_4239 A D κ H c S θ L)) (f (ec27162_8072_1_4134 H T)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) (T : Real) ↦ ec27162_8072_1_4973 A D κ H c S θ L T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5300 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_206) :=
  fun (H K : Real) ↦ ec27162_8072_1_5143 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5341 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705080) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705080) ec27162_8072_1_27) :=
  fun (H K : Real) ↦ ec27162_8072_1_5125 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5364 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_162) :=
  fun (H K : Real) ↦ ec27162_8072_1_5060 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5374 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_201) :=
  fun (H K : Real) ↦ ec27162_8072_1_5090 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5376 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996273705012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996273705012) ec27162_8072_1_6) :=
  fun (H K : Real) ↦ ec27162_8072_1_5113 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5379 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14724) ec27162_8072_1_84) :=
  fun (H K : Real) ↦ ec27162_8072_1_5009 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5414 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114612) ec27162_8072_1_36) :=
  fun (H K : Real) ↦ ec27162_8072_1_5043 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5417 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_52) :=
  fun (H B : Real) ↦ ec27162_8072_1_5149 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_5441 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 484) ec27162_8072_1_212) :=
  fun (B T : Real) ↦ ec27162_8072_1_5094 B T

omit g in
theorem ec27162_8072_1_5451 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_212 (ec27162_8072_1_1616 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_5168 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5453 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_9) :=
  fun (H K : Real) ↦ ec27162_8072_1_5064 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5463 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18114680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18114680) ec27162_8072_1_185) :=
  fun (H K : Real) ↦ ec27162_8072_1_5020 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5475 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3084) ec27162_8072_1_73) :=
  fun (H K : Real) ↦ ec27162_8072_1_5127 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5482 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_519) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_5177 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5484 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1126) :=
  fun (H c B : Real) ↦ ec27162_8072_1_5182 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_5485 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1202) :=
  fun (H c B : Real) ↦ ec27162_8072_1_5183 H c B

omit g in
@[reducible] noncomputable def ec27162_8072_1_5486 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_320) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_5184 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5489 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_681) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_5180 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5491 :
    Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_211) :=
  fun (H B : Real) (θ : Int) ↦ ec27162_8072_1_5186 H B θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5503 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1262) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5214 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5506 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1425) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5190 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5517 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1333) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5230 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5525 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_968) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5233 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5528 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1127) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5202 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5531 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_817) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5209 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5532 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1287) :=
  fun (H B K T : Real) ↦ ec27162_8072_1_5221 H B K T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5535 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1288) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5195 H c B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5539 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 562949953421314000000003600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 562949953421314000000003600) ec27162_8072_1_1089) :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5198 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5541 :
    Real → Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4255844) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4255844) ec27162_8072_1_1362) :=
  fun (H c B T : Real) ↦ ec27162_8072_1_5204 H c B T

omit g in
theorem ec27162_8072_1_5548 :
    ∀ (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.z₀ A D κ H c S i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) A H)) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5243 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5549 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5238 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5550 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S))) → Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.σ A D κ H c S) (Sum.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (Sum.{0, 0} (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)) (Prod.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S)))) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5249 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5551 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5246 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5552 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5241 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5553 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5247 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5554 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5253 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5555 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5251 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5556 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars A D κ H c S) :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5240 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5557 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S) Int → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5236 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5558 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5250 A D κ H c S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5560 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5257 A D κ H c S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5562 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5256 A D κ H c S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5563 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5254 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5564 :
    (A D κ H c : Real) → (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) → Int → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.M A D κ H c S → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Vars' A D κ H c S → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) ↦ ec27162_8072_1_5259 A D κ H c S θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5565 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5258 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5566 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_5260 A D κ H c B S

omit g in
@[reducible] noncomputable def ec27162_8072_1_5568 :
    (A D κ H c : Real) → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → Real :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5273 A D κ H c B S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5570 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Real :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_5269 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_5575 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Int → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_5265 A D κ H c S θ L

omit g in
@[reducible] noncomputable def ec27162_8072_1_5577 :
    (A D κ H c : Real) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Int → Nat → Int :=
  fun (A D κ H c : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (θ : Int) (L : Nat) ↦ ec27162_8072_1_5270 A D κ H c S θ L

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

lemma prec_le : (v.params.prec T : ℝ) ≤ exp (-10 * g.size) * T :=
  Nat.floor_le (by positivity)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
end


