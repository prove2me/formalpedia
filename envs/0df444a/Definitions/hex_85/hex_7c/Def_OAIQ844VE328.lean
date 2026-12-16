-- Prove2me | Definitions.hex_85.hex_7c.Def_OAIQ844VE328
-- name    : OAIQ844VE328
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:28:05.166512+00:00
-- url     : https://prove2.me/theorems/857c0496-6699-57dc-9b64-5d6885729d7c
-- title:
--   Definitions bundle OAIQ844VE328 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 440 declarations of OpenAI's Lean: 67 definitions and 373 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_318`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_323`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_332`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_587`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_594`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_612`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_614`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_616`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_627`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_634`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_643`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_655`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_666`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_670`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_676`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_682`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_685`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_699` and 27 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE304`, `OAIQ844VE305`, `OAIQ844VE306`, `OAIQ844VE307`, `OAIQ844VE308`, `OAIQ844VE309`, `OAIQ844VE310` and `OAIQ844VE311` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE342` and `OAIQ844VE349`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.RingTheory.Congruence.Defs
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_19.hex_3f.Def_OAIQ844VE304
import Definitions.hex_0b.hex_e5.Def_OAIQ844VE305
import Definitions.hex_d8.hex_a6.Def_OAIQ844VE306
import Definitions.hex_a0.hex_cf.Def_OAIQ844VE307
import Definitions.hex_a5.hex_3f.Def_OAIQ844VE308
import Definitions.hex_8c.hex_d1.Def_OAIQ844VE309
import Definitions.hex_ff.hex_ad.Def_OAIQ844VE310
import Definitions.hex_2b.hex_21.Def_OAIQ844VE311

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
theorem ec27162_7006_1_2438 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_761 A D κ H c S) (ec27162_7006_1_702 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_767 ec27162_7006_1_748) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_7006_1_2034 A D κ H c B K S) (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_761 A D κ H c S) ec27162_7006_1_767 ec27162_7006_1_748 (ec27162_7006_1_2033 A D κ H c B K S ec27162_7006_1_68 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_837 A D κ H c S) (ec27162_7006_1_2203 A D κ H c B K S)) (ec27162_7006_1_2036 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_761 A D κ H c S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec27162_7006_1_2206 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2439 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_767 ec27162_7006_1_748) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2438 A D κ H c B K S (ec27162_7006_1_729 A D κ H c S).2.2.2

omit g in
theorem ec27162_7006_1_2453 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 1)) ec27162_7006_1_1088) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2040 A D κ H c B K S ec27162_7006_1_1088 Bool.false (nat_lit 1) (ec27162_7006_1_2439 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2477 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) ec27162_7006_1_1235 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1118 ec27162_7006_1_1235) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2038 A D κ H c B K S ec27162_7006_1_1118 ec27162_7006_1_1235 Bool.false Bool.false (ec27162_7006_1_2453 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2617 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_7006_1_740) (Nat.mul (nat_lit 100) ec27162_7006_1_1130) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2122 A D κ H c B K S (nat_lit 100) (ec27162_7006_1_2596 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2686 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1118 ec27162_7006_1_1235) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2477 A D κ H c B K S (ec27162_7006_1_2388 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2693 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) ec27162_7006_1_1694 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1557 ec27162_7006_1_1694) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2038 A D κ H c B K S ec27162_7006_1_1557 ec27162_7006_1_1694 Bool.false Bool.false (ec27162_7006_1_2686 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2757 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1557 ec27162_7006_1_1694) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2693 A D κ H c B K S (ec27162_7006_1_2483 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2764 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) ec27162_7006_1_1886 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1864 ec27162_7006_1_1886) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2038 A D κ H c B K S ec27162_7006_1_1864 ec27162_7006_1_1886 Bool.false Bool.true (ec27162_7006_1_2757 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2780 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT ec27162_7006_1_270 ec27162_7006_1_762 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1081 ec27162_7006_1_1167) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2671 A D κ H c B K S (ec27162_7006_1_2617 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2781 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1081 ec27162_7006_1_1167) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2780 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit g in
theorem ec27162_7006_1_2787 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 40)) ec27162_7006_1_1499) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1499 Bool.true (nat_lit 40) (ec27162_7006_1_2781 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2796 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1723 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1523 ec27162_7006_1_1723) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1523 ec27162_7006_1_1723 Bool.true Bool.false (ec27162_7006_1_2787 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2827 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1523 ec27162_7006_1_1723) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2796 A D κ H c B K S (ec27162_7006_1_2444 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2846 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1793 ec27162_7006_1_1870) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2800 A D κ H c B K S g (ec27162_7006_1_2827 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2849 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_2045 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1952 ec27162_7006_1_2045) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1952 ec27162_7006_1_2045 Bool.true Bool.false (ec27162_7006_1_2846 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2859 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1952 ec27162_7006_1_2045) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2849 A D κ H c B K S g (ec27162_7006_1_2856 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2860 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_2143 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_2126 ec27162_7006_1_2143) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_2126 ec27162_7006_1_2143 Bool.true Bool.true (ec27162_7006_1_2859 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_3209 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_2983 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec27162_7006_1_3098 A H) (ec27162_7006_1_3116 A D κ H c B K S) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec27162_7006_1_1527 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec27162_7006_1_3179 H B K)) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_2983 A D κ H c S)) (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec27162_7006_1_3098 A H) (ec27162_7006_1_3116 A D κ H c B K S)) ↦ ec27162_7006_1_3120 A D κ H c B K S (ec27162_7006_1_3179 H B K) (ec27162_7006_1_3142 A D κ H c B K S g h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 72) ec27162_7006_1_707 (ec27162_7006_1_2030 A D κ H c B K S) (Nat.add ec27162_7006_1_1864 ec27162_7006_1_1886) (ec27162_7006_1_3116 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_7006_1_3179 H B K)) ec27162_7006_1_913 (Nat.mul (nat_lit 2) ec27162_7006_1_971) (ec27162_7006_1_2180 A D κ H c B K S) (ec27162_7006_1_2041 A D κ H c B K S (ec27162_7006_1_3179 H B K) ec27162_7006_1_971 (nat_lit 2) (ec27162_7006_1_2033 A D κ H c B K S ec27162_7006_1_661 (ec27162_7006_1_3179 H B K) (ec27162_7006_1_1970 A D κ H c B K S) (ec27162_7006_1_2032 A D κ H c B K S))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec27162_7006_1_2764 A D κ H c B K S (ec27162_7006_1_2708 A D κ H c B K S (ec27162_7006_1_2038 A D κ H c B K S ec27162_7006_1_1150 ec27162_7006_1_1331 Bool.false Bool.true (ec27162_7006_1_2040 A D κ H c B K S ec27162_7006_1_1100 Bool.false (nat_lit 1) (ec27162_7006_1_2421 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27162_7006_1_2983 A D κ H c S) (ec27162_7006_1_386 A H) (@OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.small A D κ H c S (ec27162_7006_1_200 A D κ H c S)) h_1))) (ec27162_7006_1_2293 A D κ H c B K S h_2)))))

omit g in
theorem ec27162_7006_1_3210 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_2983 A D κ H c S) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec27162_7006_1_3098 A H) (ec27162_7006_1_3116 A D κ H c B K S) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_753 H K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_2983 A D κ H c S)) (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec27162_7006_1_3098 A H) (ec27162_7006_1_3116 A D κ H c B K S)) ↦ ec27162_7006_1_3171 H K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_3163 H K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_7006_1_3179 H B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec27162_7006_1_1424 H B K).1 (ec27162_7006_1_3169 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec27162_7006_1_3179 H B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_3179 H B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec27162_7006_1_3187 H B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec27162_7006_1_3179 H B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_3179 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec27162_7006_1_3187 H B K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_7006_1_3179 H B K)).1 ((ec27162_7006_1_1413 H B K).1 (ec27162_7006_1_3169 B K) (ec27162_7006_1_393 (ec27162_7006_1_3163 H K) ec27162_7006_1_513 (ec27162_7006_1_273 (ec27162_7006_1_3175 H K) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_rules (ec27162_7006_1_672 H K)).1 (ec27162_7006_1_3177 H K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 118836) ec27162_7006_1_132 (ec27162_7006_1_1493 H B K) (Nat.add ec27162_7006_1_735 ec27162_7006_1_511) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_7006_1_3187 H B K) (nat_lit 0) (ec27162_7006_1_176 ec27162_7006_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec27162_7006_1_3182 H B K)) (ec27162_7006_1_3183 H B K ec27162_7006_1_33 (ec27162_7006_1_3187 H B K) ec27162_7006_1_483 (ec27162_7006_1_3180 H B K)) (nat_lit 1279) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_3182 H B K) ec27162_7006_1_735 ec27162_7006_1_511 Bool.true Bool.true (ec27162_7006_1_3186 H B K ec27162_7006_1_269 (ec27162_7006_1_3184 H B K) ec27162_7006_1_318 ec27162_7006_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_7006_1_3182 H B K) ec27162_7006_1_157 ec27162_7006_1_188 (nat_lit 28429) (ec27162_7006_1_3183 H B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118836)) (ec27162_7006_1_3181 H B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_7006_1_3182 H B K) (ec27162_7006_1_3187 H B K) ec27162_7006_1_373 (nat_lit 1280) (ec27162_7006_1_3185 H B K ec27162_7006_1_33 (ec27162_7006_1_3187 H B K) ec27162_7006_1_483 (ec27162_7006_1_3180 H B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 265320) ec27162_7006_1_350 (ec27162_7006_1_1845 A D κ H c B K S) (Nat.add ec27162_7006_1_899 ec27162_7006_1_1469) ec27162_7006_1_269 (ec27162_7006_1_3184 H B K) (Nat.mul (nat_lit 28429) ec27162_7006_1_453) (Nat.mul (nat_lit 1280) ec27162_7006_1_674) (ec27162_7006_1_3196 A D κ H c B K S (nat_lit 28429) (ec27162_7006_1_3203 A D κ H c B K S)) (ec27162_7006_1_3202 A D κ H c B K S (ec27162_7006_1_3187 H B K) ec27162_7006_1_674 (nat_lit 1280) (ec27162_7006_1_3199 A D κ H c B K S ec27162_7006_1_201 (ec27162_7006_1_3187 H B K) (ec27162_7006_1_3206 A D κ H c B K S) (ec27162_7006_1_3198 A D κ H c B K S))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec27162_7006_1_3195 A D κ H c B K S ec27162_7006_1_899 ec27162_7006_1_1469 Bool.true Bool.true (ec27162_7006_1_3189 A D κ H c B K S ec27162_7006_1_869 Bool.true (nat_lit 255) (ec27162_7006_1_3190 A D κ H c B K S ec27162_7006_1_774 ec27162_7006_1_260 ec27162_7006_1_613 ec27162_7006_1_589 (ec27162_7006_1_3202 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_575 (nat_lit 10) (ec27162_7006_1_3199 A D κ H c B K S ec27162_7006_1_4 ec27162_7006_1_740 ec27162_7006_1_455 (ec27162_7006_1_3194 A D κ H c B K S))) (ec27162_7006_1_3196 A D κ H c B K S (nat_lit 7) (ec27162_7006_1_3203 A D κ H c B K S)) ec27162_7006_1_2120)) (ec27162_7006_1_3195 A D κ H c B K S ec27162_7006_1_931 ec27162_7006_1_1174 Bool.true Bool.false (ec27162_7006_1_3189 A D κ H c B K S ec27162_7006_1_883 Bool.true (nat_lit 9) (ec27162_7006_1_3190 A D κ H c B K S ec27162_7006_1_295 (ec27162_7006_1_2992 A D κ H c B K S) ec27162_7006_1_583 ec27162_7006_1_677 (ec27162_7006_1_3202 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_434 (nat_lit 5865) (ec27162_7006_1_3199 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 265320)) (ec27162_7006_1_2132 A D κ H c B K S))) (ec27162_7006_1_3193 A D κ H c B K S (ec27162_7006_1_3205 A D κ H c B K S) ec27162_7006_1_617 (nat_lit 256) (ec27162_7006_1_3192 A D κ H c B K S ec27162_7006_1_145 (ec27162_7006_1_3205 A D κ H c B K S) ec27162_7006_1_955 (ec27162_7006_1_3201 A D κ H c B K S))) (ec27162_7006_1_3044 A D κ H c B K S g h))) (ec27162_7006_1_3189 A D κ H c B K S ec27162_7006_1_1127 Bool.false (nat_lit 2559) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_7006_1_3191 A D κ H c B K S) (ec27162_7006_1_3205 A D κ H c B K S) (ec27162_7006_1_1547 H B K) ec27162_7006_1_607 ec27162_7006_1_922 (ec27162_7006_1_3199 A D κ H c B K S ec27162_7006_1_145 (ec27162_7006_1_3205 A D κ H c B K S) ec27162_7006_1_955 (ec27162_7006_1_3201 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_3191 A D κ H c B K S) (ec27162_7006_1_3187 H B K) ec27162_7006_1_770 ec27162_7006_1_648 ec27162_7006_1_631 (ec27162_7006_1_3192 A D κ H c B K S ec27162_7006_1_201 (ec27162_7006_1_3187 H B K) (ec27162_7006_1_3206 A D κ H c B K S) (ec27162_7006_1_3198 A D κ H c B K S)) (ec27162_7006_1_3193 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_565 (nat_lit 1) (ec27162_7006_1_3192 A D κ H c B K S ec27162_7006_1_4 ec27162_7006_1_740 ec27162_7006_1_455 (ec27162_7006_1_3194 A D κ H c B K S)))) (ec27162_7006_1_3209 A D κ H c B K S g h h_1 h_2))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_7006_1_3182 H B K) ec27162_7006_1_379 Bool.true (nat_lit 28428) (ec27162_7006_1_3186 H B K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_230 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_3182 H B K)) (ec27162_7006_1_3185 H B K (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118836)) (ec27162_7006_1_3181 H B K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certifying the full Taylor probes

Amplification gives the radius needed for the bounded-degree Vojta
power-splitting argument. The common jet is already a unit at the target.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter Probe

variable (g : JetAgreement)

variable {ι : Type}

theorem ec73979_3284_1_1523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1404 g T p

theorem ec73979_3284_1_1526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1384 g T p

theorem ec73979_3284_1_1534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1387 g p hp

theorem ec73979_3284_1_1542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d e : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → @LE.le.{0} Real Real.instLE d e → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w e f :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1422 g p hp

theorem ec73979_3284_1_1547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1383 g T p

theorem ec73979_3284_1_1548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → ∀ (n : Nat), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) d) (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)))))) f n) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1389 g p hp

theorem ec73979_3284_1_1552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1406 g T p

theorem ec73979_3284_1_1553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), p_1 w → @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1423 g p hp

theorem ec73979_3284_1_1555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1392 g T p

theorem ec73979_3284_1_1556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1398 g T p

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec24948_3334_1_1891 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_1889 g))

theorem ec24948_3334_1_1894 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_464 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec24948_3334_1_464 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (ec24948_3334_1_458 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec24948_3334_1_1889 g)

theorem ec24948_3334_1_1920 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_138 ec24948_3334_1_919 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_3334_1_138) (Nat.mul n ec24948_3334_1_919) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1909 g a A ec24948_3334_1_138 ec24948_3334_1_919

theorem ec24948_3334_1_1928 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_3334_1_627 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec24948_3334_1_920 g) (ec24948_3334_1_627 g) Bool.false (nat_lit 1) (nat_lit 2) (ec24948_3334_1_1093 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec24948_3334_1_1927 g)

theorem ec24948_3334_1_1931 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) ec24948_3334_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_743) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_743 ec24948_3334_1_87 (ec24948_3334_1_1830 g a A) (ec24948_3334_1_1844 g a A)

theorem ec24948_3334_1_1954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_687) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_687 ec24948_3334_1_95 (ec24948_3334_1_1805 g a A) (ec24948_3334_1_1942 g a A)

theorem ec24948_3334_1_1955 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) ec24948_3334_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_687) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_687 ec24948_3334_1_95 (ec24948_3334_1_1805 g a A) (ec24948_3334_1_1942 g a A)

theorem ec24948_3334_1_1979 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_661 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_666) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_666 (ec24948_3334_1_661 g) (ec24948_3334_1_1798 g a A) (ec24948_3334_1_1953 g a A)

theorem ec24948_3334_1_1994 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_95) ec24948_3334_1_1090 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_661 g) ec24948_3334_1_95)) (Nat.add ec24948_3334_1_1077 ec24948_3334_1_1090) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1846 g a A (ec24948_3334_1_661 g) ec24948_3334_1_95 ec24948_3334_1_1077 ec24948_3334_1_1090 (ec24948_3334_1_1979 g a A)

theorem ec24948_3334_1_2021 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (ec24948_3334_1_93 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_619) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_619 (ec24948_3334_1_93 g) (ec24948_3334_1_1772 g a A) (ec24948_3334_1_2004 g a A)

theorem ec24948_3334_1_2023 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_95 ec24948_3334_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1129 ec24948_3334_1_1095) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1852 g a A ec24948_3334_1_106 ec24948_3334_1_95 ec24948_3334_1_1129 ec24948_3334_1_1095 (ec24948_3334_1_1854 g a A ec24948_3334_1_87 ec24948_3334_1_1129 (ec24948_3334_1_1931 g a A)) (ec24948_3334_1_1955 g a A)

theorem ec24948_3334_1_2024 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1129 ec24948_3334_1_1095) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2023 g a A ec24948_3334_1_34

theorem ec24948_3334_1_2033 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1516) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1516 Bool.false (nat_lit 1638399) (ec24948_3334_1_2024 g a A)

theorem ec24948_3334_1_2039 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (ec24948_3334_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_600) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_600 (ec24948_3334_1_924 g) (ec24948_3334_1_1757 g a A) (ec24948_3334_1_2022 g a A)

theorem ec24948_3334_1_2051 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1359 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1520 ec24948_3334_1_1359) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1520 ec24948_3334_1_1359 Bool.false Bool.false (ec24948_3334_1_2033 g a A)

theorem ec24948_3334_1_2066 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_1069 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_769) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_769 (ec24948_3334_1_1069 g a A) (ec24948_3334_1_1838 g a A) (ec24948_3334_1_2042 g a A)

theorem ec24948_3334_1_2088 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_777 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_543) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_543 (ec24948_3334_1_777 g) (ec24948_3334_1_1685 g a A) (ec24948_3334_1_2071 g a A)

theorem ec24948_3334_1_2089 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_1069 g a A))) (Nat.mul (nat_lit 65536) ec24948_3334_1_1221) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1917 g a A (ec24948_3334_1_1069 g a A) ec24948_3334_1_1221 (nat_lit 65536) (ec24948_3334_1_2066 g a A)

theorem ec24948_3334_1_2094 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_661 g) ec24948_3334_1_95)) (Nat.add ec24948_3334_1_1077 ec24948_3334_1_1090) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1994 g a A (ec24948_3334_1_1954 g a A)

theorem ec24948_3334_1_2101 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_1059 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_753) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_753 (ec24948_3334_1_1059 g a A) (ec24948_3334_1_1828 g a A) (ec24948_3334_1_2067 g a A)

theorem ec24948_3334_1_2105 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_93 g) ec24948_3334_1_1058 → @LE.le.{0} Real Real.instLE (ec24948_3334_1_777 g) (ec24948_3334_1_93 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_982 ec24948_3334_1_1058) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1850 g a A (ec24948_3334_1_777 g) (ec24948_3334_1_93 g) ec24948_3334_1_982 ec24948_3334_1_1058 (ec24948_3334_1_2088 g a A)

theorem ec24948_3334_1_2110 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1059 g a A) ec24948_3334_1_198) ec24948_3334_1_1505 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_1069 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1059 g a A) ec24948_3334_1_198) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1227 ec24948_3334_1_1505) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1908 g a A (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_1069 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1059 g a A) ec24948_3334_1_198) ec24948_3334_1_1227 ec24948_3334_1_1505 (ec24948_3334_1_2089 g a A)

theorem ec24948_3334_1_2111 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_924 g) ec24948_3334_1_1049 → @Eq.{1} Real (ec24948_3334_1_924 g) (ec24948_3334_1_713 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1481 ec24948_3334_1_1049) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1852 g a A (ec24948_3334_1_713 g) (ec24948_3334_1_924 g) ec24948_3334_1_1481 ec24948_3334_1_1049 (ec24948_3334_1_2094 g a A)

theorem ec24948_3334_1_2123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) ec24948_3334_1_198 ec24948_3334_1_931 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1059 g a A) ec24948_3334_1_198) (Nat.add ec24948_3334_1_1211 ec24948_3334_1_931) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1911 g a A (ec24948_3334_1_1059 g a A) ec24948_3334_1_198 ec24948_3334_1_1211 ec24948_3334_1_931 (ec24948_3334_1_2101 g a A)

theorem ec24948_3334_1_2179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) ec24948_3334_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_340) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_340 ec24948_3334_1_92 (ec24948_3334_1_1126 g) (ec24948_3334_1_2168 g a A)

theorem ec24948_3334_1_2181 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_340) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_340 ec24948_3334_1_92 (ec24948_3334_1_1126 g) (ec24948_3334_1_2168 g a A)

theorem ec24948_3334_1_2223 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_225) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_225 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_3334_1_1050 g) (ec24948_3334_1_2180 g a A)

theorem ec24948_3334_1_2225 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) ec24948_3334_1_158 ec24948_3334_1_1137 → @Eq.{1} Real ec24948_3334_1_92 ec24948_3334_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_869 ec24948_3334_1_1137) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1849 g a A ec24948_3334_1_92 ec24948_3334_1_158 ec24948_3334_1_869 ec24948_3334_1_1137 (ec24948_3334_1_2181 g a A)

theorem ec24948_3334_1_2232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_90 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_181) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_181 (ec24948_3334_1_90 g) (ec24948_3334_1_934 g) (ec24948_3334_1_2224 g a A)

theorem ec24948_3334_1_2233 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (ec24948_3334_1_90 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_181) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_181 (ec24948_3334_1_90 g) (ec24948_3334_1_934 g) (ec24948_3334_1_2224 g a A)

theorem ec24948_3334_1_2234 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) ec24948_3334_1_198 ec24948_3334_1_790 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198) (Nat.add ec24948_3334_1_844 ec24948_3334_1_790) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1845 g a A (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_3334_1_198 ec24948_3334_1_844 ec24948_3334_1_790 (ec24948_3334_1_2223 g a A)

theorem ec24948_3334_1_2241 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_90 g))) (Nat.mul (nat_lit 65536) ec24948_3334_1_817) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1847 g a A (ec24948_3334_1_90 g) ec24948_3334_1_817 (nat_lit 65536) (ec24948_3334_1_2232 g a A)

theorem ec24948_3334_1_2243 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) ec24948_3334_1_527 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_117) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_117 ec24948_3334_1_527 (ec24948_3334_1_660 g) (ec24948_3334_1_2231 g a A)

theorem ec24948_3334_1_2245 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) ec24948_3334_1_92 ec24948_3334_1_879 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_90 g) ec24948_3334_1_92) (Nat.add ec24948_3334_1_814 ec24948_3334_1_879) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1845 g a A (ec24948_3334_1_90 g) ec24948_3334_1_92 ec24948_3334_1_814 ec24948_3334_1_879 (ec24948_3334_1_2233 g a A)

theorem ec24948_3334_1_2256 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (ec24948_3334_1_504 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758 ec24948_3334_1_24) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1842 g a A ec24948_3334_1_24 (ec24948_3334_1_504 g) ec24948_3334_1_326 (ec24948_3334_1_2244 g a A)

theorem ec24948_3334_1_2258 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553600000276917964500) ec24948_3334_1_758 (ec24948_3334_1_1834 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_504 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_758 ec24948_3334_1_24) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1840 g a A ec24948_3334_1_24 (ec24948_3334_1_504 g) ec24948_3334_1_326 (ec24948_3334_1_2244 g a A)

theorem ec24948_3334_1_2260 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_317 g) ec24948_3334_1_1213 → @LT.lt.{0} Real Real.instLT (ec24948_3334_1_151 g) (ec24948_3334_1_317 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_831 ec24948_3334_1_1213) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1855 g a A (ec24948_3334_1_151 g) (ec24948_3334_1_317 g) ec24948_3334_1_831 ec24948_3334_1_1213 (ec24948_3334_1_2241 g a A)

theorem ec24948_3334_1_2269 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_92 ec24948_3334_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_869 ec24948_3334_1_1137) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2225 g a A (ec24948_3334_1_1851 g a A ec24948_3334_1_87 ec24948_3334_1_1129 (nat_lit 2) (ec24948_3334_1_1931 g a A))

theorem ec24948_3334_1_2270 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_869 ec24948_3334_1_1137) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2269 g a A ec24948_3334_1_209

theorem ec24948_3334_1_2276 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_504 g))) ec24948_3334_1_784 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1854 g a A (ec24948_3334_1_504 g) ec24948_3334_1_784 (ec24948_3334_1_2256 g a A)

theorem ec24948_3334_1_2278 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_263 g) ec24948_3334_1_1236 → @Eq.{1} Real (ec24948_3334_1_504 g) (ec24948_3334_1_263 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_783 ec24948_3334_1_1236) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1849 g a A (ec24948_3334_1_504 g) (ec24948_3334_1_263 g) ec24948_3334_1_783 ec24948_3334_1_1236 (ec24948_3334_1_2258 g a A)

theorem ec24948_3334_1_2286 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1422) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1422 Bool.false (nat_lit 1638399) (ec24948_3334_1_2270 g a A)

theorem ec24948_3334_1_2287 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (ec24948_3334_1_535 g) ec24948_3334_1_1104 → @Eq.{1} Real (ec24948_3334_1_535 g) (ec24948_3334_1_515 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_784 ec24948_3334_1_1104) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1852 g a A (ec24948_3334_1_515 g) (ec24948_3334_1_535 g) ec24948_3334_1_784 ec24948_3334_1_1104 (ec24948_3334_1_2276 g a A)

theorem ec24948_3334_1_2306 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real ec24948_3334_1_87 ec24948_3334_1_527 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1130 ec24948_3334_1_802) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1849 g a A ec24948_3334_1_87 ec24948_3334_1_527 ec24948_3334_1_1130 ec24948_3334_1_802 (ec24948_3334_1_1840 g a A ec24948_3334_1_743 ec24948_3334_1_87 (ec24948_3334_1_1830 g a A) (ec24948_3334_1_1844 g a A)) (ec24948_3334_1_2243 g a A)

theorem ec24948_3334_1_2307 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1130 ec24948_3334_1_802) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2306 g a A (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec24948_3334_1_2309 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1431 ec24948_3334_1_1428) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1431 ec24948_3334_1_1428 Bool.false Bool.false (ec24948_3334_1_2286 g a A)

theorem ec24948_3334_1_2310 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (ec24948_3334_1_777 g) (ec24948_3334_1_93 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_982 ec24948_3334_1_1058) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2105 g a A (ec24948_3334_1_2021 g a A)

theorem ec24948_3334_1_2311 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_982 ec24948_3334_1_1058) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2310 g a A (ec24948_3334_1_1178 g)

theorem ec24948_3334_1_2320 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 4915199)) ec24948_3334_1_1372) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1372 Bool.false (nat_lit 4915199) (ec24948_3334_1_2307 g a A)

theorem ec24948_3334_1_2321 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1414) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1414 Bool.false (nat_lit 1638399) (ec24948_3334_1_2311 g a A)

theorem ec24948_3334_1_2332 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1649 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1399 ec24948_3334_1_1649) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1399 ec24948_3334_1_1649 Bool.false Bool.false (ec24948_3334_1_2320 g a A)

theorem ec24948_3334_1_2334 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_924 g) (ec24948_3334_1_713 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1481 ec24948_3334_1_1049) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2111 g a A (ec24948_3334_1_2039 g a A)

theorem ec24948_3334_1_2344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_93 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_604) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_604 (ec24948_3334_1_93 g) (ec24948_3334_1_1749 g a A) (ec24948_3334_1_2329 g a A)

theorem ec24948_3334_1_2361 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1481 ec24948_3334_1_1049) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2334 g a A (ec24948_3334_1_1928 g)

theorem ec24948_3334_1_2371 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_924 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895 ec24948_3334_1_576) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1903 g a A ec24948_3334_1_576 (ec24948_3334_1_924 g) (ec24948_3334_1_1728 g a A) (ec24948_3334_1_2345 g a A)

theorem ec24948_3334_1_2373 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_535 g) (ec24948_3334_1_515 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_784 ec24948_3334_1_1104) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2287 g a A (ec24948_3334_1_1842 g a A ec24948_3334_1_697 (ec24948_3334_1_535 g) (ec24948_3334_1_1812 g a A) (ec24948_3334_1_1940 g a A))

theorem ec24948_3334_1_2374 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_784 ec24948_3334_1_1104) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2373 g a A (ec24948_3334_1_508 g)

theorem ec24948_3334_1_2376 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1594) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1594 Bool.false (nat_lit 1638399) (ec24948_3334_1_2361 g a A)

theorem ec24948_3334_1_2382 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1341) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1341 Bool.false (nat_lit 1638399) (ec24948_3334_1_2374 g a A)

theorem ec24948_3334_1_2383 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_3334_1_93 g)) ec24948_3334_1_1133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_924 g) (ec24948_3334_1_93 g))) (Nat.add ec24948_3334_1_1113 ec24948_3334_1_1133) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1913 g a A (ec24948_3334_1_924 g) (ec24948_3334_1_93 g) ec24948_3334_1_1113 ec24948_3334_1_1133 (ec24948_3334_1_2371 g a A)

theorem ec24948_3334_1_2385 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) (ec24948_3334_1_1004 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 ec24948_3334_1_553) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A ec24948_3334_1_553 (ec24948_3334_1_1004 g) (ec24948_3334_1_1695 g a A) (ec24948_3334_1_2370 g a A)

theorem ec24948_3334_1_2488 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1843 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_90 g) ec24948_3334_1_92) (Nat.add ec24948_3334_1_814 ec24948_3334_1_879) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2245 g a A (ec24948_3334_1_2179 g a A)

theorem ec24948_3334_1_2494 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1520 ec24948_3334_1_1359) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2051 g a A (ec24948_3334_1_2382 g a A)

theorem ec24948_3334_1_2506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1715 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1662 ec24948_3334_1_1715) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1662 ec24948_3334_1_1715 Bool.false Bool.false (ec24948_3334_1_2494 g a A)

theorem ec24948_3334_1_2509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A) ec24948_3334_1_45 ec24948_3334_1_313 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1904 g a A ec24948_3334_1_45 ec24948_3334_1_527 ec24948_3334_1_313 (ec24948_3334_1_2496 g a A)

theorem ec24948_3334_1_2521 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45035996268736293342359322624000) ec24948_3334_1_895 (ec24948_3334_1_1902 g a A)) ec24948_3334_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1907 g a A (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45035996268736293342359322624000)) (ec24948_3334_1_2509 g a A)

theorem ec24948_3334_1_2526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec24948_3334_1_527) (Nat.mul (nat_lit 1) ec24948_3334_1_932) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1909 g a A ec24948_3334_1_527 ec24948_3334_1_932 (nat_lit 1) (ec24948_3334_1_2507 g a A)

theorem ec24948_3334_1_2534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec24948_3334_1_138) (Nat.mul (nat_lit 1048576) ec24948_3334_1_919) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1920 g a A (nat_lit 1048576) (ec24948_3334_1_2521 g a A)

theorem ec24948_3334_1_2566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1431 ec24948_3334_1_1428) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2309 g a A (ec24948_3334_1_2321 g a A)

theorem ec24948_3334_1_2579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_924 g) (ec24948_3334_1_93 g))) (Nat.add ec24948_3334_1_1113 ec24948_3334_1_1133) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2383 g a A (ec24948_3334_1_2344 g a A)

theorem ec24948_3334_1_2582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (ec24948_3334_1_1004 g) ec24948_3334_1_1105 → @Eq.{1} Real (ec24948_3334_1_1004 g) (ec24948_3334_1_972 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1522 ec24948_3334_1_1105) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1918 g a A (ec24948_3334_1_972 g) (ec24948_3334_1_1004 g) ec24948_3334_1_1522 ec24948_3334_1_1105 (ec24948_3334_1_2579 g a A)

theorem ec24948_3334_1_2587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1059 g a A) ec24948_3334_1_198) (Nat.add ec24948_3334_1_1211 ec24948_3334_1_931) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2123 g a A (ec24948_3334_1_2534 g a A)

theorem ec24948_3334_1_2593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_504 g) (ec24948_3334_1_263 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_783 ec24948_3334_1_1236) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2278 g a A (ec24948_3334_1_2488 g a A)

theorem ec24948_3334_1_2597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_783 ec24948_3334_1_1236) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2593 g a A (ec24948_3334_1_1894 g)

theorem ec24948_3334_1_2598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_3334_1_1466) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1848 g a A ec24948_3334_1_1466 Bool.false (nat_lit 1638399) (ec24948_3334_1_2597 g a A)

theorem ec24948_3334_1_2600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1696 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1479 ec24948_3334_1_1696) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1479 ec24948_3334_1_1696 Bool.false Bool.true (ec24948_3334_1_2598 g a A)

theorem ec24948_3334_1_2607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_3334_1_1905 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1265 g a A) ec24948_3334_1_536) (Nat.add ec24948_3334_1_1153 ec24948_3334_1_940) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2296 g a A (ec24948_3334_1_2526 g a A)

theorem ec24948_3334_1_2619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LE.le.{0} Real Real.instLE (ec24948_3334_1_1299 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1265 g a A) ec24948_3334_1_536) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1272 ec24948_3334_1_1468) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1912 g a A (ec24948_3334_1_1299 g a A) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1265 g a A) ec24948_3334_1_536) ec24948_3334_1_1272 ec24948_3334_1_1468 (ec24948_3334_1_1903 g a A ec24948_3334_1_874 (ec24948_3334_1_1299 g a A) (ec24948_3334_1_1895 g a A) (ec24948_3334_1_1906 g a A)) (ec24948_3334_1_2607 g a A)

theorem ec24948_3334_1_2632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_3334_1_1069 g a A)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_3334_1_1059 g a A) ec24948_3334_1_198) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1227 ec24948_3334_1_1505) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2110 g a A (ec24948_3334_1_2587 g a A)

theorem ec24948_3334_1_2634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1399 ec24948_3334_1_1649) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2332 g a A (ec24948_3334_1_2566 g a A)

theorem ec24948_3334_1_2674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), @Eq.{1} Real (ec24948_3334_1_1004 g) (ec24948_3334_1_972 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1522 ec24948_3334_1_1105) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2582 g a A (ec24948_3334_1_2385 g a A)

theorem ec24948_3334_1_2681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.add ec24948_3334_1_1522 ec24948_3334_1_1105) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2674 g a A (ec24948_3334_1_1939 g)

theorem ec24948_3334_1_2685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1905 g a A) (Nat.mul (Nat.succ (nat_lit 11258999068426239)) ec24948_3334_1_1619) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1916 g a A ec24948_3334_1_1619 Bool.false (nat_lit 11258999068426239) (ec24948_3334_1_2681 g a A)

theorem ec24948_3334_1_2704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1662 ec24948_3334_1_1715) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_2506 g a A (ec24948_3334_1_2634 g a A)

theorem ec24948_3334_1_2706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) ec24948_3334_1_1827 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_3334_1_1843 g a A) (Nat.add ec24948_3334_1_1782 ec24948_3334_1_1827) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (A : Real) ↦ ec24948_3334_1_1853 g a A ec24948_3334_1_1782 ec24948_3334_1_1827 Bool.false Bool.true (ec24948_3334_1_2704 g a A)

theorem ec24948_4418_1_1464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)) (ec24948_4418_1_1245 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_240 ec24948_4418_1_150) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1369 g T a ec24948_4418_1_150 (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1295 g T a) (ec24948_4418_1_1367 g T a)

theorem ec24948_4418_1_1568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_339 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_584) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_584 (ec24948_4418_1_339 g T) (ec24948_4418_1_1451 g T a) (ec24948_4418_1_1540 g T a)

theorem ec24948_4418_1_1576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 34359738368) (ec24948_4418_1_863 g))) (Nat.mul (nat_lit 34359738368) ec24948_4418_1_1079) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1506 g T a (ec24948_4418_1_863 g) ec24948_4418_1_1079 (nat_lit 34359738368) (ec24948_4418_1_1501 g T a ec24948_4418_1_766 (ec24948_4418_1_863 g) (ec24948_4418_1_1494 g T a) (ec24948_4418_1_1530 g T a))

theorem ec24948_4418_1_1579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) (Nat.add ec24948_4418_1_635 ec24948_4418_1_745) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1189 g ec24948_4418_1_635 ec24948_4418_1_745 Bool.true Bool.false (ec24948_4418_1_1186 g ec24948_4418_1_603 Bool.true (nat_lit 6399) (ec24948_4418_1_1188 g ec24948_4418_1_125 ec24948_4418_1_222 ec24948_4418_1_453 ec24948_4418_1_398 (ec24948_4418_1_1190 g ec24948_4418_1_75 ec24948_4418_1_420 (nat_lit 100) (ec24948_4418_1_1181 g ec24948_4418_1_133 ec24948_4418_1_75 (ec24948_4418_1_1112 g) (ec24948_4418_1_1182 g))) (ec24948_4418_1_1218 g (nat_lit 69) (ec24948_4418_1_1447 g)) (ec24948_4418_1_247 ec24948_4418_1_564 (ec24948_4418_1_514 ec24948_4418_1_528) ec24948_4418_1_125 ec24948_4418_1_222 (Nat.mul (nat_lit 100) ec24948_4418_1_357) ec24948_4418_1_281 (ec24948_4418_1_679 ec24948_4418_1_75 ec24948_4418_1_357 (nat_lit 100) (ec24948_4418_1_656 ec24948_4418_1_99 ec24948_4418_1_75 ec24948_4418_1_455 ec24948_4418_1_669)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec24948_4418_1_666 ec24948_4418_1_175 ec24948_4418_1_281 (ec24948_4418_1_679 ec24948_4418_1_121 ec24948_4418_1_209 (nat_lit 69) (ec24948_4418_1_656 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec24948_4418_1_1226))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_4418_1_666 ec24948_4418_1_509 ec24948_4418_1_528 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_4418_1_666 ec24948_4418_1_175 ec24948_4418_1_127 ec24948_4418_1_277 ec24948_4418_1_333 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_4418_1_666 ec24948_4418_1_121 ec24948_4418_1_226 (nat_lit 69) (ec24948_4418_1_667 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec24948_4418_1_1226)) (ec24948_4418_1_679 ec24948_4418_1_76 ec24948_4418_1_278 (nat_lit 100) (ec24948_4418_1_656 ec24948_4418_1_40 ec24948_4418_1_76 ec24948_4418_1_311 ec24948_4418_1_1086)) ec24948_4418_1_1518) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_4418_1_666 ec24948_4418_1_497 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec24948_4418_1_666 ec24948_4418_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_76) ec24948_4418_1_338 ec24948_4418_1_289 (ec24948_4418_1_667 ec24948_4418_1_99 ec24948_4418_1_75 ec24948_4418_1_455 ec24948_4418_1_669) (ec24948_4418_1_667 ec24948_4418_1_40 ec24948_4418_1_76 ec24948_4418_1_311 ec24948_4418_1_1086) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)))))))) (ec24948_4418_1_1186 g ec24948_4418_1_713 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_4418_1_1184 g) (ec24948_4418_1_877 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_602 g) ec24948_4418_1_75) ec24948_4418_1_304 ec24948_4418_1_579 (ec24948_4418_1_1181 g (nat_lit 1) (ec24948_4418_1_877 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71629200)) (ec24948_4418_1_1448 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_4418_1_1184 g) (ec24948_4418_1_602 g) ec24948_4418_1_75 ec24948_4418_1_378 ec24948_4418_1_415 (ec24948_4418_1_1179 g ec24948_4418_1_92 (ec24948_4418_1_602 g) (ec24948_4418_1_968 g) (ec24948_4418_1_1358 g)) (ec24948_4418_1_1179 g ec24948_4418_1_133 ec24948_4418_1_75 (ec24948_4418_1_1112 g) (ec24948_4418_1_1182 g))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec24948_4418_1_863 g) (ec24948_4418_1_571 g) Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec24948_4418_1_571 g) ec24948_4418_1_475 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec24948_4418_1_435 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))) (@Eq.refl.{1} Bool Bool.true)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_460 g) (ec24948_4418_1_580 g) ((ec24948_4418_1_450 g).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec24948_4418_1_81 (ec24948_4418_1_536 g) (Nat.add ec24948_4418_1_376 ec24948_4418_1_448) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_423 g) (nat_lit 0) (ec24948_4418_1_112 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_4418_1_616 g)) (ec24948_4418_1_612 g (nat_lit 1) (ec24948_4418_1_423 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec24948_4418_1_1047 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_616 g) ec24948_4418_1_376 ec24948_4418_1_448 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_616 g) ec24948_4418_1_273 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_616 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (nat_lit 0) ec24948_4418_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_4418_1_616 g)) (ec24948_4418_1_614 g ec24948_4418_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_478 g) (ec24948_4418_1_617 g)) (ec24948_4418_1_1489 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_4418_1_616 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (ec24948_4418_1_423 g) ec24948_4418_1_276 ec24948_4418_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_616 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_235 (nat_lit 4) (ec24948_4418_1_612 g ec24948_4418_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_478 g) (ec24948_4418_1_617 g))) (ec24948_4418_1_614 g (nat_lit 1) (ec24948_4418_1_423 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec24948_4418_1_1047 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_4418_1_423 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 0) (ec24948_4418_1_410 g)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24948_4418_1_580 g) (ec24948_4418_1_460 g) (ec24948_4418_1_1003 g))))))

theorem ec24948_4418_1_1605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_326 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_760) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_760 (ec24948_4418_1_326 g a) (ec24948_4418_1_1492 g T a) (ec24948_4418_1_1543 g T a)

theorem ec24948_4418_1_1607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_326 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_760) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_760 (ec24948_4418_1_326 g a) (ec24948_4418_1_1492 g T a) (ec24948_4418_1_1543 g T a)

theorem ec24948_4418_1_1626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) ec24948_4418_1_121 ec24948_4418_1_828 → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_870 g) ec24948_4418_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1082 ec24948_4418_1_828) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1509 g T a (ec24948_4418_1_870 g) ec24948_4418_1_121 ec24948_4418_1_1082 ec24948_4418_1_828 (ec24948_4418_1_1576 g T a)

theorem ec24948_4418_1_1649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_20 g a)) ec24948_4418_1_1122 → @Eq.{1} Real (ec24948_4418_1_326 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_20 g a)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1071 ec24948_4418_1_1122) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1513 g T a (ec24948_4418_1_326 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_20 g a)) ec24948_4418_1_1071 ec24948_4418_1_1122 (ec24948_4418_1_1605 g T a)

theorem ec24948_4418_1_1650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_863 g) ec24948_4418_1_1077 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_326 g a) (ec24948_4418_1_863 g)) (Nat.add ec24948_4418_1_1074 ec24948_4418_1_1077) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (ec24948_4418_1_326 g a) (ec24948_4418_1_863 g) ec24948_4418_1_1074 ec24948_4418_1_1077 (ec24948_4418_1_1607 g T a)

theorem ec24948_4418_1_1672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_594 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_739) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_739 (ec24948_4418_1_594 g) (ec24948_4418_1_1488 g T a) (ec24948_4418_1_1606 g T a)

theorem ec24948_4418_1_1673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_594 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_739) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_739 (ec24948_4418_1_594 g) (ec24948_4418_1_1488 g T a) (ec24948_4418_1_1606 g T a)

theorem ec24948_4418_1_1675 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_949 g) (Nat.add ec24948_4418_1_521 ec24948_4418_1_533) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1639 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_949 g) ec24948_4418_1_495 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_4418_1_949 g) ec24948_4418_1_637 (ec24948_4418_1_70 g) ec24948_4418_1_362 ec24948_4418_1_315 (ec24948_4418_1_939 g ec24948_4418_1_93 ec24948_4418_1_637 (ec24948_4418_1_464 g) (ec24948_4418_1_945 g)) (ec24948_4418_1_940 g ec24948_4418_1_12 (ec24948_4418_1_70 g) ec24948_4418_1_265 (ec24948_4418_1_1270 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec24948_4418_1_1487)))

theorem ec24948_4418_1_1683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec24948_4418_1_186 (ec24948_4418_1_111 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_246 (ec24948_4418_1_888 g) (Nat.add ec24948_4418_1_521 ec24948_4418_1_533) ec24948_4418_1_186 (ec24948_4418_1_111 g) ec24948_4418_1_282 (Nat.mul (nat_lit 256) ec24948_4418_1_279) (ec24948_4418_1_953 g ec24948_4418_1_121 ec24948_4418_1_207 (nat_lit 5865) (ec24948_4418_1_940 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec24948_4418_1_1324 g))) (ec24948_4418_1_951 g (ec24948_4418_1_70 g) ec24948_4418_1_279 (nat_lit 256) (ec24948_4418_1_939 g ec24948_4418_1_12 (ec24948_4418_1_70 g) ec24948_4418_1_265 (ec24948_4418_1_1270 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_4418_1_1675 g)

theorem ec24948_4418_1_1695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_72 g) ec24948_4418_1_973 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_594 g) (ec24948_4418_1_72 g)) (Nat.add ec24948_4418_1_1065 ec24948_4418_1_973) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (ec24948_4418_1_594 g) (ec24948_4418_1_72 g) ec24948_4418_1_1065 ec24948_4418_1_973 (ec24948_4418_1_1672 g T a)

theorem ec24948_4418_1_1696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) (Nat.add ec24948_4418_1_342 ec24948_4418_1_427) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_920 g ec24948_4418_1_186 (ec24948_4418_1_111 g) ec24948_4418_1_342 ec24948_4418_1_427 (ec24948_4418_1_1001 g (nat_lit 5865) (ec24948_4418_1_1381 g)) (ec24948_4418_1_918 g (ec24948_4418_1_70 g) ec24948_4418_1_390 (nat_lit 256) (ec24948_4418_1_910 g ec24948_4418_1_85 (ec24948_4418_1_70 g) (ec24948_4418_1_601 g) (ec24948_4418_1_1259 g))) (ec24948_4418_1_1683 g)

theorem ec24948_4418_1_1698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_550 g) ec24948_4418_1_1089 → @Eq.{1} Real (ec24948_4418_1_594 g) (ec24948_4418_1_550 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1066 ec24948_4418_1_1089) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1513 g T a (ec24948_4418_1_594 g) (ec24948_4418_1_550 g) ec24948_4418_1_1066 ec24948_4418_1_1089 (ec24948_4418_1_1673 g T a)

theorem ec24948_4418_1_1700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) (Nat.mul (Nat.succ (nat_lit 49)) ec24948_4418_1_554) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_919 g ec24948_4418_1_554 Bool.true (nat_lit 49) (ec24948_4418_1_1696 g)

theorem ec24948_4418_1_1702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) ec24948_4418_1_995 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) (Nat.add ec24948_4418_1_595 ec24948_4418_1_995) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_921 g ec24948_4418_1_595 ec24948_4418_1_995 Bool.true Bool.true (ec24948_4418_1_1700 g)

theorem ec24948_4418_1_1709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_692 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_721) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_721 (ec24948_4418_1_692 g) (ec24948_4418_1_1485 g T a) (ec24948_4418_1_1674 g T a)

theorem ec24948_4418_1_1716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1142 ec24948_4418_1_853) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1714 g T (ec24948_4418_1_1232 g T hT)

theorem ec24948_4418_1_1721 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_4418_1_1255) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1255 Bool.false (nat_lit 1638399) (ec24948_4418_1_1716 g T hT)

theorem ec24948_4418_1_1728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_799 ec24948_4418_1_777) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1726 g T (ec24948_4418_1_728 g)

theorem ec24948_4418_1_1735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_645 g) ec24948_4418_1_1250 → @Eq.{1} Real (ec24948_4418_1_692 g) (ec24948_4418_1_645 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1058 ec24948_4418_1_1250) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1513 g T a (ec24948_4418_1_692 g) (ec24948_4418_1_645 g) ec24948_4418_1_1058 ec24948_4418_1_1250 (ec24948_4418_1_1709 g T a)

theorem ec24948_4418_1_1736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_4418_1_1085) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1085 Bool.false (nat_lit 1638399) (ec24948_4418_1_1728 g T)

theorem ec24948_4418_1_1738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_650 ec24948_4418_1_871) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1737 g T (ec24948_4418_1_573 g)

theorem ec24948_4418_1_1742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_67 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_700) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_700 (ec24948_4418_1_67 g) (ec24948_4418_1_1484 g T a) (ec24948_4418_1_1710 g T a)

theorem ec24948_4418_1_1747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_778 ec24948_4418_1_794) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1745 g T (ec24948_4418_1_1114 g)

theorem ec24948_4418_1_1748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1099 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1097 ec24948_4418_1_1099) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1097 ec24948_4418_1_1099 Bool.false Bool.false (ec24948_4418_1_1736 g T)

theorem ec24948_4418_1_1750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_4418_1_1064) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1064 Bool.false (nat_lit 1638399) (ec24948_4418_1_1738 g T)

theorem ec24948_4418_1_1755 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_4418_1_1088) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1088 Bool.false (nat_lit 1638399) (ec24948_4418_1_1747 g T)

theorem ec24948_4418_1_1756 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_594 g) (ec24948_4418_1_550 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1066 ec24948_4418_1_1089) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1698 g T a (ec24948_4418_1_1499 g T a ec24948_4418_1_775 (ec24948_4418_1_550 g) (ec24948_4418_1_1496 g T a) (ec24948_4418_1_1502 g T a))

theorem ec24948_4418_1_1757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1066 ec24948_4418_1_1089) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1756 g T a (ec24948_4418_1_574 g)

theorem ec24948_4418_1_1759 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_326 g a) (ec24948_4418_1_863 g)) (Nat.add ec24948_4418_1_1074 ec24948_4418_1_1077) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1650 g T a (ec24948_4418_1_1499 g T a ec24948_4418_1_766 (ec24948_4418_1_863 g) (ec24948_4418_1_1494 g T a) (ec24948_4418_1_1530 g T a))

theorem ec24948_4418_1_1760 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1035 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1075 ec24948_4418_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1075 ec24948_4418_1_1035 Bool.false Bool.false (ec24948_4418_1_1750 g T)

theorem ec24948_4418_1_1763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_67 g))) (Nat.mul (nat_lit 65536) ec24948_4418_1_1046) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1506 g T a (ec24948_4418_1_67 g) ec24948_4418_1_1046 (nat_lit 65536) (ec24948_4418_1_1742 g T a)

theorem ec24948_4418_1_1767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_773 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_449) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_449 (ec24948_4418_1_773 g T) (ec24948_4418_1_1345 g T a) (ec24948_4418_1_1753 g T a)

theorem ec24948_4418_1_1774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1273) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1273 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_1757 g T a)

theorem ec24948_4418_1_1781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_908 g) (Nat.add ec24948_4418_1_595 ec24948_4418_1_995) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1702 g (ec24948_4418_1_921 g ec24948_4418_1_620 ec24948_4418_1_763 Bool.true Bool.false (ec24948_4418_1_919 g ec24948_4418_1_577 Bool.true (nat_lit 255) (ec24948_4418_1_920 g ec24948_4418_1_175 ec24948_4418_1_118 ec24948_4418_1_343 ec24948_4418_1_441 (ec24948_4418_1_1001 g (nat_lit 69) (ec24948_4418_1_1381 g)) (ec24948_4418_1_918 g ec24948_4418_1_63 ec24948_4418_1_428 (nat_lit 50) (ec24948_4418_1_910 g ec24948_4418_1_141 ec24948_4418_1_63 (ec24948_4418_1_727 g) (ec24948_4418_1_909 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1752) ec24948_4418_1_132 ec24948_4418_1_562 (Nat.add ec24948_4418_1_548 ec24948_4418_1_549) ec24948_4418_1_175 ec24948_4418_1_118 (Nat.mul (nat_lit 69) ec24948_4418_1_239) (Nat.mul (nat_lit 50) ec24948_4418_1_271) (ec24948_4418_1_676 ec24948_4418_1_121 ec24948_4418_1_239 (nat_lit 69) (ec24948_4418_1_668 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1752)) ec24948_4418_1_1223)) (ec24948_4418_1_677 ec24948_4418_1_63 ec24948_4418_1_271 (nat_lit 50) (ec24948_4418_1_654 ec24948_4418_1_48 ec24948_4418_1_63 ec24948_4418_1_286 ec24948_4418_1_1087)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_4418_1_653 ec24948_4418_1_548 ec24948_4418_1_549 Bool.true Bool.false (ec24948_4418_1_678 ec24948_4418_1_523 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_4418_1_653 ec24948_4418_1_175 ec24948_4418_1_127 ec24948_4418_1_298 ec24948_4418_1_395 (ec24948_4418_1_677 ec24948_4418_1_121 ec24948_4418_1_230 (nat_lit 69) (ec24948_4418_1_654 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1752)) ec24948_4418_1_1223)) (ec24948_4418_1_676 ec24948_4418_1_76 ec24948_4418_1_340 (nat_lit 100) (ec24948_4418_1_668 ec24948_4418_1_94 ec24948_4418_1_76 ec24948_4418_1_459 ec24948_4418_1_658)) ec24948_4418_1_1518)) (ec24948_4418_1_678 ec24948_4418_1_520 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_4418_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24948_4418_1_76) ec24948_4418_1_63 ec24948_4418_1_407 ec24948_4418_1_274 (ec24948_4418_1_677 ec24948_4418_1_76 ec24948_4418_1_348 (nat_lit 2) (ec24948_4418_1_654 ec24948_4418_1_94 ec24948_4418_1_76 ec24948_4418_1_459 ec24948_4418_1_658)) (ec24948_4418_1_668 ec24948_4418_1_48 ec24948_4418_1_63 ec24948_4418_1_286 ec24948_4418_1_1087) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true)))))))) (ec24948_4418_1_919 g ec24948_4418_1_744 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_4418_1_908 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_70 g) ec24948_4418_1_63) (ec24948_4418_1_440 g) ec24948_4418_1_589 ec24948_4418_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_4418_1_908 g) (ec24948_4418_1_70 g) ec24948_4418_1_63 ec24948_4418_1_406 ec24948_4418_1_417 (ec24948_4418_1_906 g ec24948_4418_1_85 (ec24948_4418_1_70 g) (ec24948_4418_1_601 g) (ec24948_4418_1_1259 g)) (ec24948_4418_1_906 g ec24948_4418_1_141 ec24948_4418_1_63 (ec24948_4418_1_727 g) (ec24948_4418_1_909 g))) (ec24948_4418_1_910 g ec24948_4418_1_35 (ec24948_4418_1_440 g) ec24948_4418_1_295 (ec24948_4418_1_1328 g)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec24948_4418_1_423 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (ec24948_4418_1_410 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec24948_4418_1_1489 g)))))

theorem ec24948_4418_1_1787 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_178) ec24948_4418_1_1128 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_67 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_178) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1060 ec24948_4418_1_1128) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1509 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_67 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_178) ec24948_4418_1_1060 ec24948_4418_1_1128 (ec24948_4418_1_1763 g T a)

theorem ec24948_4418_1_1790 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec24948_4418_1_174 (ec24948_4418_1_466 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1397256) ec24948_4418_1_242 (ec24948_4418_1_846 g) (Nat.add ec24948_4418_1_595 ec24948_4418_1_995) ec24948_4418_1_174 (ec24948_4418_1_466 g) (Nat.mul (nat_lit 155457) ec24948_4418_1_261) (Nat.mul (nat_lit 6400) ec24948_4418_1_356) (ec24948_4418_1_918 g ec24948_4418_1_121 ec24948_4418_1_261 (nat_lit 155457) (ec24948_4418_1_910 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1397256)) (ec24948_4418_1_1356 g))) (ec24948_4418_1_913 g (ec24948_4418_1_440 g) ec24948_4418_1_356 (nat_lit 6400) (ec24948_4418_1_906 g ec24948_4418_1_35 (ec24948_4418_1_440 g) ec24948_4418_1_295 (ec24948_4418_1_1328 g))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec24948_4418_1_1781 g)

theorem ec24948_4418_1_1798 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_934 g) (Nat.add ec24948_4418_1_296 ec24948_4418_1_383) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_934 g) ec24948_4418_1_174 (ec24948_4418_1_466 g) ec24948_4418_1_296 ec24948_4418_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_934 g) ec24948_4418_1_121 ec24948_4418_1_203 (nat_lit 155457) (ec24948_4418_1_927 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028)) (ec24948_4418_1_1331 g))) (ec24948_4418_1_948 g (ec24948_4418_1_440 g) ec24948_4418_1_358 (nat_lit 6400) (ec24948_4418_1_935 g ec24948_4418_1_78 (ec24948_4418_1_440 g) (ec24948_4418_1_634 g) (ec24948_4418_1_929 g))) (ec24948_4418_1_1790 g)

theorem ec24948_4418_1_1799 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_934 g) ec24948_4418_1_532 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_934 g) (Nat.add ec24948_4418_1_519 ec24948_4418_1_532) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_934 g) ec24948_4418_1_519 ec24948_4418_1_532 Bool.true Bool.false (ec24948_4418_1_1798 g)

theorem ec24948_4418_1_1806 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_971 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_648) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_648 (ec24948_4418_1_971 g a) (ec24948_4418_1_1460 g T a) (ec24948_4418_1_1776 g T a)

theorem ec24948_4418_1_1808 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_934 g) (Nat.add ec24948_4418_1_519 ec24948_4418_1_532) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1799 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_934 g) ec24948_4418_1_496 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_4418_1_934 g) (ec24948_4418_1_476 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_440 g)) ec24948_4418_1_267 ec24948_4418_1_359 (ec24948_4418_1_927 g ec24948_4418_1_43 (ec24948_4418_1_476 g) ec24948_4418_1_301 (ec24948_4418_1_1267 g)) (ec24948_4418_1_927 g ec24948_4418_1_78 (ec24948_4418_1_440 g) (ec24948_4418_1_634 g) (ec24948_4418_1_929 g)) (ec24948_4418_1_450 g).1))

theorem ec24948_4418_1_1821 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_784 ec24948_4418_1_647) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1819 g T (ec24948_4418_1_1015 g)

theorem ec24948_4418_1_1826 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_4418_1_489 g) ec24948_4418_1_241 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_245 (ec24948_4418_1_878 g) (Nat.add ec24948_4418_1_519 ec24948_4418_1_532) (ec24948_4418_1_489 g) ec24948_4418_1_241 (Nat.mul (nat_lit 6400) ec24948_4418_1_264) ec24948_4418_1_302 (ec24948_4418_1_948 g (ec24948_4418_1_476 g) ec24948_4418_1_264 (nat_lit 6400) (ec24948_4418_1_935 g ec24948_4418_1_43 (ec24948_4418_1_476 g) ec24948_4418_1_301 (ec24948_4418_1_1267 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_4418_1_934 g) ec24948_4418_1_174 ec24948_4418_1_302 (ec24948_4418_1_948 g ec24948_4418_1_121 ec24948_4418_1_212 (nat_lit 155457) (ec24948_4418_1_935 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028)) (ec24948_4418_1_1331 g)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_4418_1_1808 g)

theorem ec24948_4418_1_1829 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.mul (Nat.succ (nat_lit 1638399)) ec24948_4418_1_1028) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1426 g T ec24948_4418_1_1028 Bool.false (nat_lit 1638399) (ec24948_4418_1_1821 g T)

theorem ec24948_4418_1_1836 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_326 g a) (ec24948_4418_1_863 g)) ec24948_4418_1_1272 → @Eq.{1} Real (ec24948_4418_1_971 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_326 g a) (ec24948_4418_1_863 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1033 ec24948_4418_1_1272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1513 g T a (ec24948_4418_1_971 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_326 g a) (ec24948_4418_1_863 g)) ec24948_4418_1_1033 ec24948_4418_1_1272 (ec24948_4418_1_1806 g T a)

theorem ec24948_4418_1_1837 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1013 g) (Nat.add ec24948_4418_1_368 ec24948_4418_1_296) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_1013 g) (ec24948_4418_1_489 g) ec24948_4418_1_241 ec24948_4418_1_368 ec24948_4418_1_296 (ec24948_4418_1_1017 g (ec24948_4418_1_476 g) ec24948_4418_1_267 (nat_lit 6400) (ec24948_4418_1_1011 g ec24948_4418_1_43 (ec24948_4418_1_476 g) ec24948_4418_1_301 (ec24948_4418_1_1304 g))) (ec24948_4418_1_1017 g ec24948_4418_1_121 ec24948_4418_1_203 (nat_lit 155457) (ec24948_4418_1_1011 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028)) (ec24948_4418_1_1348 g))) (ec24948_4418_1_1826 g)

theorem ec24948_4418_1_1838 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1013 g) ec24948_4418_1_530 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1013 g) (Nat.add ec24948_4418_1_512 ec24948_4418_1_530) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_1013 g) ec24948_4418_1_512 ec24948_4418_1_530 Bool.true Bool.false (ec24948_4418_1_1837 g)

theorem ec24948_4418_1_1853 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1013 g) (Nat.add ec24948_4418_1_512 ec24948_4418_1_530) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1838 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_1013 g) ec24948_4418_1_507 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_4418_1_1013 g) (ec24948_4418_1_602 g) (ec24948_4418_1_476 g) ec24948_4418_1_359 ec24948_4418_1_264 (ec24948_4418_1_1011 g ec24948_4418_1_78 (ec24948_4418_1_602 g) (ec24948_4418_1_634 g) (ec24948_4418_1_1008 g)) (ec24948_4418_1_1010 g ec24948_4418_1_43 (ec24948_4418_1_476 g) ec24948_4418_1_301 (ec24948_4418_1_1304 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec24948_4418_1_580 g) (ec24948_4418_1_460 g) (ec24948_4418_1_1003 g))))

theorem ec24948_4418_1_1856 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_4418_1_629 g) ec24948_4418_1_241 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_245 (ec24948_4418_1_975 g) (Nat.add ec24948_4418_1_512 ec24948_4418_1_530) (ec24948_4418_1_629 g) ec24948_4418_1_241 ec24948_4418_1_383 ec24948_4418_1_302 (ec24948_4418_1_1016 g (ec24948_4418_1_602 g) ec24948_4418_1_358 (nat_lit 6400) (ec24948_4418_1_1010 g ec24948_4418_1_78 (ec24948_4418_1_602 g) (ec24948_4418_1_634 g) (ec24948_4418_1_1008 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_4418_1_1013 g) ec24948_4418_1_174 ec24948_4418_1_302 (ec24948_4418_1_1016 g ec24948_4418_1_121 ec24948_4418_1_212 (nat_lit 155457) (ec24948_4418_1_1010 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028)) (ec24948_4418_1_1348 g)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_4418_1_1853 g)

theorem ec24948_4418_1_1869 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_553 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_600) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_600 (ec24948_4418_1_553 g) (ec24948_4418_1_1455 g T a) (ec24948_4418_1_1846 g T a)

theorem ec24948_4418_1_1870 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_553 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_600) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_600 (ec24948_4418_1_553 g) (ec24948_4418_1_1455 g T a) (ec24948_4418_1_1846 g T a)

theorem ec24948_4418_1_1903 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) (Nat.add ec24948_4418_1_416 ec24948_4418_1_403) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1188 g (ec24948_4418_1_629 g) ec24948_4418_1_241 ec24948_4418_1_416 ec24948_4418_1_403 (ec24948_4418_1_1190 g (ec24948_4418_1_602 g) ec24948_4418_1_380 (nat_lit 6400) (ec24948_4418_1_1181 g ec24948_4418_1_92 (ec24948_4418_1_602 g) (ec24948_4418_1_968 g) (ec24948_4418_1_1358 g))) (ec24948_4418_1_1218 g (nat_lit 155457) (ec24948_4418_1_1447 g)) (ec24948_4418_1_1856 g)

theorem ec24948_4418_1_1906 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) (Nat.mul (Nat.succ (nat_lit 99)) ec24948_4418_1_591) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1186 g ec24948_4418_1_591 Bool.true (nat_lit 99) (ec24948_4418_1_1903 g)

theorem ec24948_4418_1_1908 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) ec24948_4418_1_999 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) (Nat.add ec24948_4418_1_615 ec24948_4418_1_999) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1189 g ec24948_4418_1_615 ec24948_4418_1_999 Bool.true Bool.true (ec24948_4418_1_1906 g)

theorem ec24948_4418_1_1915 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_596 g) ec24948_4418_1_980 → @Eq.{1} Real (ec24948_4418_1_596 g) (ec24948_4418_1_553 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1020 ec24948_4418_1_980) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1504 g T a (ec24948_4418_1_553 g) (ec24948_4418_1_596 g) ec24948_4418_1_1020 ec24948_4418_1_980 (ec24948_4418_1_1869 g T a)

theorem ec24948_4418_1_1964 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_116 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_525) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_525 (ec24948_4418_1_116 T) (ec24948_4418_1_1393 g T a) (ec24948_4418_1_1955 g T a)

theorem ec24948_4418_1_1969 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1097 ec24948_4418_1_1099) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1748 g T (ec24948_4418_1_1755 g T)

theorem ec24948_4418_1_1971 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1184 g) (Nat.add ec24948_4418_1_615 ec24948_4418_1_999) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1908 g (ec24948_4418_1_1579 g)

theorem ec24948_4418_1_1972 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1264 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1283 ec24948_4418_1_1264) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1283 ec24948_4418_1_1264 Bool.false Bool.false (ec24948_4418_1_1969 g T)

theorem ec24948_4418_1_1974 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_596 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_510) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_510 (ec24948_4418_1_596 g) (ec24948_4418_1_1387 g T a) (ec24948_4418_1_1965 g T a)

theorem ec24948_4418_1_1975 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_596 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_510) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_510 (ec24948_4418_1_596 g) (ec24948_4418_1_1387 g T a) (ec24948_4418_1_1965 g T a)

theorem ec24948_4418_1_1983 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_116 T)) ec24948_4418_1_986 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_596 g) (ec24948_4418_1_116 T))) (Nat.add ec24948_4418_1_976 ec24948_4418_1_986) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1512 g T a (ec24948_4418_1_596 g) (ec24948_4418_1_116 T) ec24948_4418_1_976 ec24948_4418_1_986 (ec24948_4418_1_1975 g T a)

theorem ec24948_4418_1_1984 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_4418_1_885 g) ec24948_4418_1_200 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 71629200) ec24948_4418_1_204 (ec24948_4418_1_1152 g) (Nat.add ec24948_4418_1_615 ec24948_4418_1_999) (ec24948_4418_1_885 g) ec24948_4418_1_200 (Nat.mul (nat_lit 6400) ec24948_4418_1_319) ec24948_4418_1_381 (ec24948_4418_1_1191 g (ec24948_4418_1_877 g) ec24948_4418_1_319 (nat_lit 6400) (ec24948_4418_1_1179 g (nat_lit 1) (ec24948_4418_1_877 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71629200)) (ec24948_4418_1_1448 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_4418_1_1184 g) ec24948_4418_1_180 ec24948_4418_1_381 (ec24948_4418_1_1191 g ec24948_4418_1_121 ec24948_4418_1_366 (nat_lit 159873) (ec24948_4418_1_1179 g ec24948_4418_1_3 ec24948_4418_1_121 (ec24948_4418_1_899 g) (ec24948_4418_1_1414 g)))) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) (ec24948_4418_1_1971 g)

theorem ec24948_4418_1_1986 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_72 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_488) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_488 (ec24948_4418_1_72 g) (ec24948_4418_1_1383 g T a) (ec24948_4418_1_1973 g T a)

theorem ec24948_4418_1_1987 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_72 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_488) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_488 (ec24948_4418_1_72 g) (ec24948_4418_1_1383 g T a) (ec24948_4418_1_1973 g T a)

theorem ec24948_4418_1_1994 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) (Nat.add ec24948_4418_1_372 ec24948_4418_1_382) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1164 g (ec24948_4418_1_885 g) ec24948_4418_1_200 ec24948_4418_1_372 ec24948_4418_1_382 (ec24948_4418_1_1160 g (ec24948_4418_1_877 g) ec24948_4418_1_266 (nat_lit 6400) (ec24948_4418_1_1155 g (nat_lit 1) (ec24948_4418_1_877 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15866920)) (ec24948_4418_1_1443 g))) (ec24948_4418_1_1160 g ec24948_4418_1_121 ec24948_4418_1_331 (nat_lit 159873) (ec24948_4418_1_1155 g ec24948_4418_1_13 ec24948_4418_1_121 (ec24948_4418_1_898 g) (ec24948_4418_1_1407 g))) (ec24948_4418_1_1984 g)

theorem ec24948_4418_1_1995 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) (Nat.mul (Nat.succ (nat_lit 9)) ec24948_4418_1_538) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1161 g ec24948_4418_1_538 Bool.true (nat_lit 9) (ec24948_4418_1_1994 g)

theorem ec24948_4418_1_1997 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_718 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_471) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_471 (ec24948_4418_1_718 g T) (ec24948_4418_1_1361 g T a) (ec24948_4418_1_1985 g T a)

theorem ec24948_4418_1_1998 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_718 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_471) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_471 (ec24948_4418_1_718 g T) (ec24948_4418_1_1361 g T a) (ec24948_4418_1_1985 g T a)

theorem ec24948_4418_1_1999 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) ec24948_4418_1_636 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) (Nat.add ec24948_4418_1_566 ec24948_4418_1_636) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1165 g ec24948_4418_1_566 ec24948_4418_1_636 Bool.true Bool.true (ec24948_4418_1_1995 g)

theorem ec24948_4418_1_2000 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1075 ec24948_4418_1_1035) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1760 g T (ec24948_4418_1_1829 g T)

theorem ec24948_4418_1_2001 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_72 g)) ec24948_4418_1_972 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_718 g T) (ec24948_4418_1_72 g))) (Nat.add ec24948_4418_1_964 ec24948_4418_1_972) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1512 g T a (ec24948_4418_1_718 g T) (ec24948_4418_1_72 g) ec24948_4418_1_964 ec24948_4418_1_972 (ec24948_4418_1_1997 g T a)

theorem ec24948_4418_1_2004 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_787 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_436) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_436 (ec24948_4418_1_787 g T) (ec24948_4418_1_1340 g T a) (ec24948_4418_1_1996 g T a)

theorem ec24948_4418_1_2005 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_971 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_326 g a) (ec24948_4418_1_863 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1033 ec24948_4418_1_1272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1836 g T a (ec24948_4418_1_1759 g T a)

theorem ec24948_4418_1_2006 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1033 ec24948_4418_1_1272) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2005 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec24948_4418_1_326 g a) (ec24948_4418_1_854 g))

theorem ec24948_4418_1_2007 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) (Nat.add ec24948_4418_1_566 ec24948_4418_1_636) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1999 g (ec24948_4418_1_1161 g ec24948_4418_1_604 Bool.true (nat_lit 223999) (ec24948_4418_1_1164 g ec24948_4418_1_484 ec24948_4418_1_188 ec24948_4418_1_447 ec24948_4418_1_400 (ec24948_4418_1_1160 g ec24948_4418_1_467 ec24948_4418_1_424 (nat_lit 10) (ec24948_4418_1_1155 g ec24948_4418_1_135 ec24948_4418_1_467 (ec24948_4418_1_1029 g) (ec24948_4418_1_1158 g))) (ec24948_4418_1_1163 g ec24948_4418_1_121 ec24948_4418_1_364 (nat_lit 7) (ec24948_4418_1_1444 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec24948_4418_1_105 ec24948_4418_1_626 (Nat.add ec24948_4418_1_316 ec24948_4418_1_231) ec24948_4418_1_484 ec24948_4418_1_188 (Nat.mul (nat_lit 10) ec24948_4418_1_197) (Nat.mul (nat_lit 7) ec24948_4418_1_154) (ec24948_4418_1_710 ec24948_4418_1_467 ec24948_4418_1_197 (nat_lit 10) (ec24948_4418_1_703 ec24948_4418_1_56 ec24948_4418_1_467 ec24948_4418_1_270 ec24948_4418_1_704)) (ec24948_4418_1_716 ec24948_4418_1_121 ec24948_4418_1_154 (nat_lit 7) (ec24948_4418_1_707 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec24948_4418_1_1116)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_4418_1_705 ec24948_4418_1_480 ec24948_4418_1_185 ec24948_4418_1_316 ec24948_4418_1_231 (ec24948_4418_1_716 ec24948_4418_1_467 ec24948_4418_1_248 (nat_lit 100) (ec24948_4418_1_707 ec24948_4418_1_56 ec24948_4418_1_467 ec24948_4418_1_270 ec24948_4418_1_704)) (ec24948_4418_1_710 ec24948_4418_1_121 ec24948_4418_1_156 (nat_lit 70) (ec24948_4418_1_703 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec24948_4418_1_1116)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))

theorem ec24948_4418_1_2008 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) ec24948_4418_1_639 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) (Nat.add ec24948_4418_1_922 ec24948_4418_1_639) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1165 g ec24948_4418_1_922 ec24948_4418_1_639 Bool.true Bool.true (ec24948_4418_1_2007 g)

theorem ec24948_4418_1_2016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec24948_4418_1_1326) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1326 Bool.false (nat_lit 858993459199) (ec24948_4418_1_2006 g T a)

theorem ec24948_4418_1_2020 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1154 g) (Nat.add ec24948_4418_1_922 ec24948_4418_1_639) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_2008 g (ec24948_4418_1_1165 g ec24948_4418_1_461 ec24948_4418_1_434 Bool.false Bool.true (ec24948_4418_1_1161 g ec24948_4418_1_421 Bool.false (nat_lit 63999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_4418_1_1154 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_164 (nat_lit 0) ec24948_4418_1_404 (ec24948_4418_1_1162 g) (ec24948_4418_1_1157 g ec24948_4418_1_95 ec24948_4418_1_164 (ec24948_4418_1_974 g) (ec24948_4418_1_1353 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec24948_4418_1_164 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec24948_4418_1_1161 g ec24948_4418_1_396 Bool.true (nat_lit 30729) (ec24948_4418_1_1164 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 (nat_lit 0) ec24948_4418_1_364 (ec24948_4418_1_1162 g) (ec24948_4418_1_1444 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

theorem ec24948_4418_1_2025 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_394) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_394 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1167 g a) (ec24948_4418_1_2013 g T a)

theorem ec24948_4418_1_2026 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_394) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_394 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1167 g a) (ec24948_4418_1_2013 g T a)

theorem ec24948_4418_1_2028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1275 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1330 ec24948_4418_1_1275) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1330 ec24948_4418_1_1275 Bool.false Bool.false (ec24948_4418_1_2016 g T a)

theorem ec24948_4418_1_2029 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_4418_1_996 g) ec24948_4418_1_164 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 15866920) ec24948_4418_1_233 (ec24948_4418_1_1120 g) (Nat.add ec24948_4418_1_922 ec24948_4418_1_639) (ec24948_4418_1_996 g) ec24948_4418_1_164 (Nat.add ec24948_4418_1_292 ec24948_4418_1_451) (ec24948_4418_1_250 ec24948_4418_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_4418_1_1154 g) (ec24948_4418_1_877 g) ec24948_4418_1_482 ec24948_4418_1_292 ec24948_4418_1_451 (ec24948_4418_1_1157 g (nat_lit 1) (ec24948_4418_1_877 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15866920)) (ec24948_4418_1_1443 g)) (ec24948_4418_1_1163 g ec24948_4418_1_467 ec24948_4418_1_419 (nat_lit 35) (ec24948_4418_1_1157 g ec24948_4418_1_135 ec24948_4418_1_467 (ec24948_4418_1_1029 g) (ec24948_4418_1_1158 g)))) (ec24948_4418_1_1155 g ec24948_4418_1_95 ec24948_4418_1_164 (ec24948_4418_1_974 g) (ec24948_4418_1_1353 g)) (nat_lit 63999) (@Eq.refl.{1} Bool Bool.true) (ec24948_4418_1_2020 g)

theorem ec24948_4418_1_2030 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec24948_4418_1_121 (ec24948_4418_1_870 g) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec24948_4418_1_121 (ec24948_4418_1_870 g)) ec24948_4418_1_164 (ec24948_4418_1_996 g) (ec24948_4418_1_87 (nat_lit 35) ec24948_4418_1_121 (ec24948_4418_1_863 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec24948_4418_1_2029 g)

theorem ec24948_4418_1_2031 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 390) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) (Nat.mul (nat_lit 390) ec24948_4418_1_914) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1506 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_914 (nat_lit 390) (ec24948_4418_1_2026 g T a)

theorem ec24948_4418_1_2032 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (Nat.mul (nat_lit 300) ec24948_4418_1_911) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1510 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_911 (nat_lit 300) (ec24948_4418_1_2025 g T a)

theorem ec24948_4418_1_2033 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec24948_4418_1_870 g) ec24948_4418_1_121 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec24948_4418_1_121 (ec24948_4418_1_870 g) (ec24948_4418_1_2030 g)

theorem ec24948_4418_1_2034 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_355) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_355 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1108 g a) (ec24948_4418_1_2024 g T a)

theorem ec24948_4418_1_2035 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_355) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_355 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1108 g a) (ec24948_4418_1_2024 g T a)

theorem ec24948_4418_1_2039 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_65 g))) ec24948_4418_1_931 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_4418_1_1500 g T a) (ec24948_4418_1_65 g) ec24948_4418_1_931 (ec24948_4418_1_2032 g T a)

theorem ec24948_4418_1_2041 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_285) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_285 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1073 g a) (ec24948_4418_1_2036 g T a)

theorem ec24948_4418_1_2042 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_285) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_285 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1073 g a) (ec24948_4418_1_2036 g T a)

theorem ec24948_4418_1_2043 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_911 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_900 ec24948_4418_1_911) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_900 ec24948_4418_1_911 (ec24948_4418_1_2034 g T a)

theorem ec24948_4418_1_2047 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_553 g) ec24948_4418_1_1019 → @Eq.{1} Real (ec24948_4418_1_553 g) (ec24948_4418_1_107 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_931 ec24948_4418_1_1019) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1504 g T a (ec24948_4418_1_107 g) (ec24948_4418_1_553 g) ec24948_4418_1_931 ec24948_4418_1_1019 (ec24948_4418_1_2039 g T a)

theorem ec24948_4418_1_2048 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_610) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_198) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_198 ec24948_4418_1_610 (ec24948_4418_1_831 g a) (ec24948_4418_1_2040 g T a)

theorem ec24948_4418_1_2050 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) ec24948_4418_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_198) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_198 ec24948_4418_1_610 (ec24948_4418_1_831 g a) (ec24948_4418_1_2040 g T a)

theorem ec24948_4418_1_2051 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) ec24948_4418_1_178 ec24948_4418_1_850 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_178) (Nat.add ec24948_4418_1_895 ec24948_4418_1_850) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_178 ec24948_4418_1_895 ec24948_4418_1_850 (ec24948_4418_1_2042 g T a)

theorem ec24948_4418_1_2052 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_904 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_897 ec24948_4418_1_904) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_897 ec24948_4418_1_904 (ec24948_4418_1_2041 g T a)

theorem ec24948_4418_1_2058 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_140) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_140 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_741 g a) (ec24948_4418_1_2049 g T a)

theorem ec24948_4418_1_2059 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_140) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_140 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_741 g a) (ec24948_4418_1_2049 g T a)

theorem ec24948_4418_1_2061 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_872 → @LE.le.{0} Real Real.instLE ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_887 ec24948_4418_1_872) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_887 ec24948_4418_1_872 (ec24948_4418_1_2048 g T a)

theorem ec24948_4418_1_2066 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_594 g) (ec24948_4418_1_72 g)) (Nat.add ec24948_4418_1_1065 ec24948_4418_1_973) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1695 g T a (ec24948_4418_1_1987 g T a)

theorem ec24948_4418_1_2067 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_550 g) (ec24948_4418_1_101 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1092 ec24948_4418_1_925) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1513 g T a (ec24948_4418_1_550 g) (ec24948_4418_1_101 g) ec24948_4418_1_1092 ec24948_4418_1_925 (ec24948_4418_1_1501 g T a ec24948_4418_1_775 (ec24948_4418_1_550 g) (ec24948_4418_1_1496 g T a) (ec24948_4418_1_1502 g T a)) (ec24948_4418_1_2031 g T a)

theorem ec24948_4418_1_2068 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1092 ec24948_4418_1_925) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2067 g T a (ec24948_4418_1_1018 g)

theorem ec24948_4418_1_2069 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_20 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_100) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_100 (ec24948_4418_1_20 g a) ec24948_4418_1_633 (ec24948_4418_1_2060 g T a)

theorem ec24948_4418_1_2070 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_20 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_100) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_100 (ec24948_4418_1_20 g a) ec24948_4418_1_633 (ec24948_4418_1_2060 g T a)

theorem ec24948_4418_1_2072 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_20 g a) ec24948_4418_1_860 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_20 g a)) (Nat.add ec24948_4418_1_872 ec24948_4418_1_860) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_20 g a) ec24948_4418_1_872 ec24948_4418_1_860 (ec24948_4418_1_2059 g T a)

theorem ec24948_4418_1_2073 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_895 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_874 ec24948_4418_1_895) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_874 ec24948_4418_1_895 (ec24948_4418_1_2058 g T a)

theorem ec24948_4418_1_2081 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_467) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_17) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_17 ec24948_4418_1_467 ec24948_4418_1_305 (ec24948_4418_1_2071 g T a)

theorem ec24948_4418_1_2082 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1249) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1249 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2068 g T a)

theorem ec24948_4418_1_2083 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_872 → @LE.le.{0} Real Real.instLE (ec24948_4418_1_20 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_861 ec24948_4418_1_872) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a (ec24948_4418_1_20 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_861 ec24948_4418_1_872 (ec24948_4418_1_2069 g T a)

theorem ec24948_4418_1_2086 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 202661880325395441691027046400)) (ec24948_4418_1_2080 g T a)

theorem ec24948_4418_1_2088 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec24948_4418_1_467)) (Nat.mul (nat_lit 100) ec24948_4418_1_848) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1506 g T a ec24948_4418_1_467 ec24948_4418_1_848 (nat_lit 100) (ec24948_4418_1_2081 g T a)

theorem ec24948_4418_1_2091 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1253 ec24948_4418_1_1297) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1253 ec24948_4418_1_1297 Bool.false Bool.false (ec24948_4418_1_2082 g T a)

theorem ec24948_4418_1_2094 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_4418_1_121)) (Nat.mul (nat_lit 10000000000) ec24948_4418_1_822) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1506 g T a ec24948_4418_1_121 ec24948_4418_1_822 (nat_lit 10000000000) (ec24948_4418_1_2086 g T a)

theorem ec24948_4418_1_2095 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec24948_4418_1_121) (Nat.mul (nat_lit 70) ec24948_4418_1_828) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1515 g T a (nat_lit 70) (ec24948_4418_1_2085 g T a)

theorem ec24948_4418_1_2096 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) ec24948_4418_1_185 ec24948_4418_1_841 → @LT.lt.{0} Real Real.instLT ec24948_4418_1_480 ec24948_4418_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_865 ec24948_4418_1_841) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1509 g T a ec24948_4418_1_480 ec24948_4418_1_185 ec24948_4418_1_865 ec24948_4418_1_841 (ec24948_4418_1_2088 g T a)

theorem ec24948_4418_1_2098 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add (nat_lit 0) ec24948_4418_1_828) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1509 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 (nat_lit 0) ec24948_4418_1_828 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_4418_1_1500 g T a)) (ec24948_4418_1_2085 g T a)

theorem ec24948_4418_1_2099 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add (nat_lit 0) ec24948_4418_1_828) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2098 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec24948_4418_1_2100 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) ec24948_4418_1_610 ec24948_4418_1_882 → @Eq.{1} Real ec24948_4418_1_610 ec24948_4418_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_838 ec24948_4418_1_882) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1504 g T a ec24948_4418_1_192 ec24948_4418_1_610 ec24948_4418_1_838 ec24948_4418_1_882 (ec24948_4418_1_2094 g T a)

theorem ec24948_4418_1_2101 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 50665470036234051155572817894)) ec24948_4418_1_852) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_852 Bool.true (nat_lit 50665470036234051155572817894) (ec24948_4418_1_2099 g T a)

theorem ec24948_4418_1_2103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1118 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_868 ec24948_4418_1_1118) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_868 ec24948_4418_1_1118 Bool.true Bool.true (ec24948_4418_1_2101 g T a)

theorem ec24948_4418_1_2107 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_596 g) (ec24948_4418_1_553 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1020 ec24948_4418_1_980) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1915 g T a (ec24948_4418_1_1974 g T a)

theorem ec24948_4418_1_2108 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1020 ec24948_4418_1_980) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2107 g T a (ec24948_4418_1_573 g)

theorem ec24948_4418_1_2110 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1330 ec24948_4418_1_1275) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2028 g T a (ec24948_4418_1_1774 g T a)

theorem ec24948_4418_1_2111 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec24948_4418_1_870 g) ec24948_4418_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1082 ec24948_4418_1_828) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1626 g T a (ec24948_4418_1_2085 g T a)

theorem ec24948_4418_1_2113 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1236) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1236 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2108 g T a)

theorem ec24948_4418_1_2115 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1240 ec24948_4418_1_1229) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1240 ec24948_4418_1_1229 Bool.false Bool.false (ec24948_4418_1_2113 g T a)

theorem ec24948_4418_1_2116 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_692 g) (ec24948_4418_1_645 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1058 ec24948_4418_1_1250) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1735 g T a (ec24948_4418_1_2066 g T a)

theorem ec24948_4418_1_2117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1058 ec24948_4418_1_1250) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2116 g T a (ec24948_4418_1_1268 g)

theorem ec24948_4418_1_2119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1319) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1319 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2117 g T a)

theorem ec24948_4418_1_2122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1288 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1320 ec24948_4418_1_1288) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1320 ec24948_4418_1_1288 Bool.false Bool.true (ec24948_4418_1_2119 g T a)

theorem ec24948_4418_1_2125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_596 g) (ec24948_4418_1_116 T))) (Nat.add ec24948_4418_1_976 ec24948_4418_1_986) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1983 g T a (ec24948_4418_1_1964 g T a)

theorem ec24948_4418_1_2128 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_718 g T) ec24948_4418_1_965 → @Eq.{1} Real (ec24948_4418_1_718 g T) (ec24948_4418_1_674 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1219 ec24948_4418_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1504 g T a (ec24948_4418_1_674 g T) (ec24948_4418_1_718 g T) ec24948_4418_1_1219 ec24948_4418_1_965 (ec24948_4418_1_2125 g T a)

theorem ec24948_4418_1_2130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_553 g) (ec24948_4418_1_107 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_931 ec24948_4418_1_1019) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2047 g T a (ec24948_4418_1_1870 g T a)

theorem ec24948_4418_1_2131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_931 ec24948_4418_1_1019) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2130 g T a (ec24948_4418_1_1015 g)

theorem ec24948_4418_1_2132 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1220) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1220 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2131 g T a)

theorem ec24948_4418_1_2133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1283 ec24948_4418_1_1264) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1972 g T (ec24948_4418_1_2000 g T)

theorem ec24948_4418_1_2134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) ec24948_4418_1_1417 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1419 g T) (Nat.add ec24948_4418_1_1359 ec24948_4418_1_1417) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_4418_1_1424 g T ec24948_4418_1_1359 ec24948_4418_1_1417 Bool.false Bool.false (ec24948_4418_1_2133 g T)

theorem ec24948_4418_1_2135 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_718 g T) (ec24948_4418_1_72 g))) (Nat.add ec24948_4418_1_964 ec24948_4418_1_972) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2001 g T a (ec24948_4418_1_1986 g T a)

theorem ec24948_4418_1_2137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_787 g T) ec24948_4418_1_952 → @Eq.{1} Real (ec24948_4418_1_787 g T) (ec24948_4418_1_764 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1205 ec24948_4418_1_952) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1504 g T a (ec24948_4418_1_764 g T) (ec24948_4418_1_787 g T) ec24948_4418_1_1205 ec24948_4418_1_952 (ec24948_4418_1_2135 g T a)

theorem ec24948_4418_1_2142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_900 ec24948_4418_1_911) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2043 g T a (ec24948_4418_1_2025 g T a)

theorem ec24948_4418_1_2143 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_900 ec24948_4418_1_911) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2142 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec24948_4418_1_2149 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 5066549580791807999)) ec24948_4418_1_1172) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1172 Bool.false (nat_lit 5066549580791807999) (ec24948_4418_1_2143 g T a)

theorem ec24948_4418_1_2153 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_897 ec24948_4418_1_904) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2052 g T a (ec24948_4418_1_2035 g T a)

theorem ec24948_4418_1_2154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_897 ec24948_4418_1_904) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2153 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.KR_order g)

theorem ec24948_4418_1_2155 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1178 ec24948_4418_1_1136) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1178 ec24948_4418_1_1136 Bool.false Bool.false (ec24948_4418_1_2149 g T a)

theorem ec24948_4418_1_2156 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 5066549580791807999)) ec24948_4418_1_1168) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1168 Bool.false (nat_lit 5066549580791807999) (ec24948_4418_1_2154 g T a)

theorem ec24948_4418_1_2157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1171 ec24948_4418_1_1317) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1171 ec24948_4418_1_1317 Bool.false Bool.false (ec24948_4418_1_2156 g T a)

theorem ec24948_4418_1_2159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_874 ec24948_4418_1_895) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2073 g T a (ec24948_4418_1_2042 g T a)

theorem ec24948_4418_1_2160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_874 ec24948_4418_1_895) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2159 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g)

theorem ec24948_4418_1_2162 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_887 ec24948_4418_1_872) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2061 g T a (ec24948_4418_1_2059 g T a)

theorem ec24948_4418_1_2163 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 5066548721798348799)) ec24948_4418_1_1146) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1146 Bool.false (nat_lit 5066548721798348799) (ec24948_4418_1_2160 g T a)

theorem ec24948_4418_1_2164 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_887 ec24948_4418_1_872) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2162 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec24948_4418_1_2168 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 5066547003811430399)) ec24948_4418_1_1141) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1141 Bool.false (nat_lit 5066547003811430399) (ec24948_4418_1_2164 g T a)

theorem ec24948_4418_1_2169 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_4418_1_20 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_861 ec24948_4418_1_872) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2083 g T a (ec24948_4418_1_2059 g T a)

theorem ec24948_4418_1_2170 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_20 g a)) (Nat.add ec24948_4418_1_872 ec24948_4418_1_860) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2072 g T a (ec24948_4418_1_2070 g T a)

theorem ec24948_4418_1_2171 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_861 ec24948_4418_1_872) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2169 g T a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate_le g a)

theorem ec24948_4418_1_2173 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1147 ec24948_4418_1_1151) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1147 ec24948_4418_1_1151 Bool.false Bool.false (ec24948_4418_1_2168 g T a)

theorem ec24948_4418_1_2175 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_178) (Nat.add ec24948_4418_1_895 ec24948_4418_1_850) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2051 g T a (ec24948_4418_1_2093 g T a)

theorem ec24948_4418_1_2176 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec24948_4418_1_1124) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1124 Bool.false (nat_lit 858993459199) (ec24948_4418_1_2171 g T a)

theorem ec24948_4418_1_2177 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec24948_4418_1_610 ec24948_4418_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_838 ec24948_4418_1_882) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2100 g T a (ec24948_4418_1_2050 g T a)

theorem ec24948_4418_1_2178 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_838 ec24948_4418_1_882) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2177 g T a ec24948_4418_1_956

theorem ec24948_4418_1_2179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1139 ec24948_4418_1_1312) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1139 ec24948_4418_1_1312 Bool.false Bool.false (ec24948_4418_1_2176 g T a)

theorem ec24948_4418_1_2180 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 5066547003811430399)) ec24948_4418_1_1121) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1121 Bool.false (nat_lit 5066547003811430399) (ec24948_4418_1_2178 g T a)

theorem ec24948_4418_1_2181 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1082 ec24948_4418_1_828) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2111 g T a (ec24948_4418_1_2033 g)

theorem ec24948_4418_1_2182 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 24)) ec24948_4418_1_1225) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1225 Bool.true (nat_lit 24) (ec24948_4418_1_2181 g T a)

theorem ec24948_4418_1_2183 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT ec24948_4418_1_480 ec24948_4418_1_185 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_865 ec24948_4418_1_841) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2096 g T a (ec24948_4418_1_2095 g T a)

theorem ec24948_4418_1_2184 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_865 ec24948_4418_1_841) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2183 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec24948_4418_1_2185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_718 g T) (ec24948_4418_1_674 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1219 ec24948_4418_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2128 g T a (ec24948_4418_1_1998 g T a)

theorem ec24948_4418_1_2186 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1219 ec24948_4418_1_965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2185 g T a (ec24948_4418_1_1232 g T hT)

theorem ec24948_4418_1_2187 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1254 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1233 ec24948_4418_1_1254) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1233 ec24948_4418_1_1254 Bool.true Bool.true (ec24948_4418_1_2182 g T a)

theorem ec24948_4418_1_2188 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 1125899906842623)) ec24948_4418_1_1111) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1111 Bool.true (nat_lit 1125899906842623) (ec24948_4418_1_2184 g T a)

theorem ec24948_4418_1_2190 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_326 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_20 g a)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1071 ec24948_4418_1_1122) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1649 g T a (ec24948_4418_1_2170 g T a)

theorem ec24948_4418_1_2191 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1071 ec24948_4418_1_1122) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2190 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_20 g a))

theorem ec24948_4418_1_2192 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1296) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1296 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2186 g T hT a)

theorem ec24948_4418_1_2194 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec24948_4418_1_1287) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1287 Bool.false (nat_lit 858993459199) (ec24948_4418_1_2191 g T a)

theorem ec24948_4418_1_2195 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1362 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1291 ec24948_4418_1_1362) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1291 ec24948_4418_1_1362 Bool.false Bool.false (ec24948_4418_1_2194 g T a)

theorem ec24948_4418_1_2196 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec24948_4418_1_787 g T) (ec24948_4418_1_764 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1205 ec24948_4418_1_952) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2137 g T a (ec24948_4418_1_2004 g T a)

theorem ec24948_4418_1_2197 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1205 ec24948_4418_1_952) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2196 g T a (ec24948_4418_1_1334 g T hT)

theorem ec24948_4418_1_2198 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1290) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1290 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2197 g T hT a)

theorem ec24948_4418_1_2199 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_67 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_178) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1060 ec24948_4418_1_1128) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1787 g T a (ec24948_4418_1_2175 g T a)

theorem ec24948_4418_1_2200 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1385 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1292 ec24948_4418_1_1385) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1292 ec24948_4418_1_1385 Bool.false Bool.true (ec24948_4418_1_2198 g T hT a)

theorem ec24948_4418_1_2201 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1060 ec24948_4418_1_1128) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2199 g T a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1490 g)))

theorem ec24948_4418_1_2203 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec24948_4418_1_1285) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1285 Bool.true (nat_lit 858993459199) (ec24948_4418_1_2201 g T a)

theorem ec24948_4418_1_2207 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1240 ec24948_4418_1_1229) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2115 g T a (ec24948_4418_1_2132 g T a)

theorem ec24948_4418_1_2208 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1386 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1337 ec24948_4418_1_1386) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1337 ec24948_4418_1_1386 Bool.false Bool.false (ec24948_4418_1_2207 g T a)

theorem ec24948_4418_1_2210 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1253 ec24948_4418_1_1297) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2091 g T a (ec24948_4418_1_2192 g T hT a)

theorem ec24948_4418_1_2211 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_868 ec24948_4418_1_1118) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2103 g T a (ec24948_4418_1_2188 g T a)

theorem ec24948_4418_1_2217 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1320 ec24948_4418_1_1288) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2122 g T a (ec24948_4418_1_2203 g T a)

theorem ec24948_4418_1_2218 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1178 ec24948_4418_1_1136) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2155 g T a (ec24948_4418_1_2180 g T a)

theorem ec24948_4418_1_2219 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1147 ec24948_4418_1_1151) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2173 g T a (ec24948_4418_1_2163 g T a)

theorem ec24948_4418_1_2221 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1337 ec24948_4418_1_1386) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2208 g T a (ec24948_4418_1_2110 g T a)

theorem ec24948_4418_1_2224 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1233 ec24948_4418_1_1254) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2187 g T a (ec24948_4418_1_2211 g T a)

theorem ec24948_4418_1_2225 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1291 ec24948_4418_1_1362) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2195 g T a (ec24948_4418_1_2210 g T hT a)

theorem ec24948_4418_1_2226 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1355 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1342 ec24948_4418_1_1355) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1342 ec24948_4418_1_1355 Bool.true Bool.false (ec24948_4418_1_2224 g T a)

theorem ec24948_4418_1_2227 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1436 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1412 ec24948_4418_1_1436) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1412 ec24948_4418_1_1436 Bool.false Bool.true (ec24948_4418_1_2225 g T hT a)

theorem ec24948_4418_1_2228 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1171 ec24948_4418_1_1317) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2157 g T a (ec24948_4418_1_2218 g T a)

theorem ec24948_4418_1_2229 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1357 ec24948_4418_1_1445) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1357 ec24948_4418_1_1445 Bool.false Bool.false (ec24948_4418_1_2228 g T a)

theorem ec24948_4418_1_2230 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1139 ec24948_4418_1_1312) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2179 g T a (ec24948_4418_1_2219 g T a)

theorem ec24948_4418_1_2234 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1292 ec24948_4418_1_1385) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2200 g T hT a (ec24948_4418_1_2217 g T a)

theorem ec24948_4418_1_2241 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1357 ec24948_4418_1_1445) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2229 g T a (ec24948_4418_1_2221 g T a)

theorem ec24948_4418_1_2242 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1342 ec24948_4418_1_1355) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2226 g T a (ec24948_4418_1_2230 g T a)

theorem ec24948_4418_1_2243 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1462 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1434 ec24948_4418_1_1462) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1434 ec24948_4418_1_1462 Bool.true Bool.false (ec24948_4418_1_2242 g T a)

theorem ec24948_4418_1_2244 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1412 ec24948_4418_1_1436) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2227 g T hT a (ec24948_4418_1_2234 g T hT a)

theorem ec24948_4418_1_2245 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1483 ec24948_4418_1_1493) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1483 ec24948_4418_1_1493 Bool.true Bool.true (ec24948_4418_1_2244 g T hT a)

theorem ec24948_4418_1_2246 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1434 ec24948_4418_1_1462) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2243 g T a (ec24948_4418_1_2241 g T a)

theorem ec24948_4418_1_2247 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1521 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1514 ec24948_4418_1_1521) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1514 ec24948_4418_1_1521 Bool.true Bool.true (ec24948_4418_1_2246 g T a)

theorem ec24948_4418_1_2251 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a

theorem ec24948_4418_1_2252 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1478 g T a

theorem ec24948_4418_1_2255 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a

theorem ec24948_4418_1_2256 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)) (ec24948_4418_1_1245 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_240 ec24948_4418_1_150) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1464 g T a

theorem ec24948_4418_1_2260 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_2248 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_2253 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec24948_4418_1_2248 g T) (ec24948_4418_1_2253 g T a) (ec24948_4418_1_2259 g T a h) (ec24948_4418_1_1316 g T hT)

theorem ec24948_4418_1_2261 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_2253 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_4418_1_1245 g T a) (ec24948_4418_1_773 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_2248 g T) (ec24948_4418_1_2253 g T a) ((ec24948_4418_1_761 g T).1 ((ec24948_4418_1_662 g T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_569 g) (ec24948_4418_1_572 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules T).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec24948_4418_1_1045 g))) (ec24948_4418_1_2259 g T a h)

@[reducible] noncomputable def ec24948_5067_1_108 :
    Nat :=
  ec24948_5067_1_95 (nat_lit 1)

@[reducible] noncomputable def ec24948_5067_1_160 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5067_1_104

@[reducible] noncomputable def ec24948_5651_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_116

@[reducible] noncomputable def ec24948_5651_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_116

@[reducible] noncomputable def ec24948_5651_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_106

@[reducible] noncomputable def ec24948_5651_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_106

@[reducible] noncomputable def ec24948_5651_1_151 :
    Nat :=
  ec24948_5651_1_133 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_160 :
    Nat :=
  ec24948_5651_1_137 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_162 :
    Nat :=
  ec24948_5651_1_126 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_177 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5651_1_151

@[reducible] noncomputable def ec24948_5651_1_178 :
    Nat :=
  Nat.mul (nat_lit 3) ec24948_5651_1_158

@[reducible] noncomputable def ec24948_5651_1_185 :
    Nat :=
  ec24948_5651_1_132 ec24948_5651_1_41

@[reducible] noncomputable def ec24948_5651_1_187 :
    Nat :=
  ec24948_5651_1_133 ec24948_5651_1_30

@[reducible] noncomputable def ec24948_5651_1_188 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_5651_1_162

@[reducible] noncomputable def ec24948_5651_1_189 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5651_1_156

@[reducible] noncomputable def ec24948_5651_1_190 :
    Nat :=
  ec24948_5651_1_138 ec24948_5651_1_21

@[reducible] noncomputable def ec24948_5651_1_193 :
    Nat :=
  ec24948_5651_1_137 ec24948_5651_1_21

@[reducible] noncomputable def ec24948_5651_1_209 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_5651_1_193

@[reducible] noncomputable def ec24948_5651_1_222 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_5651_1_190

@[reducible] noncomputable def ec24948_5651_1_228 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec24948_5651_1_177

@[reducible] noncomputable def ec24948_5651_1_242 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec24948_5651_1_189

@[reducible] noncomputable def ec24948_5651_1_263 :
    Nat :=
  ec24948_5651_1_44 ec24948_5651_1_209

@[reducible] noncomputable def ec24948_5651_1_318 :
    Nat :=
  Nat.add ec24948_5651_1_222 ec24948_5651_1_160

@[reducible] noncomputable def ec24948_5651_1_323 :
    Nat :=
  Nat.add ec24948_5651_1_178 ec24948_5651_1_185

@[reducible] noncomputable def ec24948_5651_1_332 :
    Nat :=
  Nat.add ec24948_5651_1_188 ec24948_5651_1_187

@[reducible] noncomputable def ec24948_5651_1_587 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583

theorem ec24948_5651_1_591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539 ec24948_5651_1_116 ec24948_5651_1_539 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539

@[reducible] noncomputable def ec24948_5651_1_594 :
    Nat :=
  ec24948_5651_1_587 (nat_lit 1)

theorem ec24948_5651_1_595 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539

theorem ec24948_5651_1_599 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539

@[reducible] noncomputable def ec24948_5651_1_612 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_18

@[reducible] noncomputable def ec24948_5651_1_614 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_120

@[reducible] noncomputable def ec24948_5651_1_616 :
    Nat :=
  Nat.mul (nat_lit 594) ec24948_5651_1_612

@[reducible] noncomputable def ec24948_5651_1_627 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_144

theorem ec24948_5651_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec24948_5651_1_171 g T).1 (ec24948_5651_1_574 T hT) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_pos g)

@[reducible] noncomputable def ec24948_5651_1_634 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_180

theorem ec24948_5651_1_636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_609 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_609 g) → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_5651_1_609 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_5651_1_609 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_609 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_609 g) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_609 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_5651_1_609 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_609 g) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_609 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_5651_1_89 T) → @LE.le.{0} Real Real.instLE (ec24948_5651_1_89 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_609 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_89 T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_609 g) (ec24948_5651_1_89 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_609 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_89 T)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24948_5651_1_609 g) (ec24948_5651_1_89 T)

theorem ec24948_5651_1_640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_626 g T) b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_626 g T) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_29 (ec24948_5651_1_626 g T)

@[reducible] noncomputable def ec24948_5651_1_643 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_217

theorem ec24948_5651_1_651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec24948_5651_1_633 g T) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_633 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_66 (ec24948_5651_1_633 g T)

@[reducible] noncomputable def ec24948_5651_1_655 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_252

theorem ec24948_5651_1_661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_654 g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec24948_5651_1_654 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec24948_5651_1_654 g)

theorem ec24948_5651_1_665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24948_5651_1_442 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (ec24948_5651_1_129 g T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_5651_1_442 g T) (ec24948_5651_1_129 g T) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_5651_1_337 (ec24948_5651_1_129 g T) Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 3)))

@[reducible] noncomputable def ec24948_5651_1_666 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_284

@[reducible] noncomputable def ec24948_5651_1_670 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_298

@[reducible] noncomputable def ec24948_5651_1_676 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_315

@[reducible] noncomputable def ec24948_5651_1_682 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_351

@[reducible] noncomputable def ec24948_5651_1_685 :
    Nat :=
  Nat.mul (nat_lit 4) ec24948_5651_1_676

@[reducible] noncomputable def ec24948_5651_1_699 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_380

theorem ec24948_5651_1_702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5651_1_692 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_42 (ec24948_5651_1_692 g)

theorem ec24948_5651_1_705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_693 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_693 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_9 (ec24948_5651_1_693 g)

@[reducible] noncomputable def ec24948_5651_1_706 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_389

theorem ec24948_5651_1_707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5651_1_694 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_42 (ec24948_5651_1_694 g)

theorem ec24948_5651_1_708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_689 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_689 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_9 (ec24948_5651_1_689 g)

theorem ec24948_5651_1_709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5651_1_690 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_42 (ec24948_5651_1_690 g)

theorem ec24948_5651_1_715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {b b' c : Real}, @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) (ec24948_5651_1_641 g ec24948_5651_1_227) → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_641 g ec24948_5651_1_227) b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5651_1_7 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) (ec24948_5651_1_641 g ec24948_5651_1_227)

@[reducible] noncomputable def ec24948_5651_1_717 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_411

@[reducible] noncomputable def ec24948_5651_1_721 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_421

@[reducible] noncomputable def ec24948_5651_1_726 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_437

@[reducible] noncomputable def ec24948_5651_1_732 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_5651_1_726

@[reducible] noncomputable def ec24948_5651_1_735 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_5651_1_726

@[reducible] noncomputable def ec24948_5651_1_736 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_445

@[reducible] noncomputable def ec24948_5651_1_742 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_453

@[reducible] noncomputable def ec24948_5651_1_744 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_5651_1_736

@[reducible] noncomputable def ec24948_5651_1_748 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_463

theorem ec24948_5651_1_749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_741 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_741 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_741 g T)

theorem ec24948_5651_1_753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24948_5651_1_457 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec24948_5651_1_377 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_5651_1_457 g) (ec24948_5651_1_377 g) Bool.false (nat_lit 1) (nat_lit 0) (ec24948_5651_1_159 (ec24948_5651_1_377 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

@[reducible] noncomputable def ec24948_5651_1_754 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_476

@[reducible] noncomputable def ec24948_5651_1_759 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_489

theorem ec24948_5651_1_761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g) ec24948_5651_1_63 (ec24948_5651_1_363 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec24948_5651_1_102 (ec24948_5651_1_425 g) ec24948_5651_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_5651_1_363 g) (ec24948_5651_1_462 g)

@[reducible] noncomputable def ec24948_5651_1_771 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_496

theorem ec24948_5651_1_776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_769 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_34 (ec24948_5651_1_769 g T)

theorem ec24948_5651_1_777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_769 g T) b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_769 g T) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_29 (ec24948_5651_1_769 g T)

theorem ec24948_5651_1_778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_769 g T) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_769 g T) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_769 g T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_45 (ec24948_5651_1_769 g T)

@[reducible] noncomputable def ec24948_5651_1_779 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_507

@[reducible] noncomputable def ec24948_5651_1_781 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_522

@[reducible] noncomputable def ec24948_5651_1_784 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_529

@[reducible] noncomputable def ec24948_5651_1_789 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_538

@[reducible] noncomputable def ec24948_5651_1_794 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_545

@[reducible] noncomputable def ec24948_5651_1_796 :
    Nat :=
  ec24948_5651_1_587 ec24948_5651_1_555

theorem ec24948_5651_1_798 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec24948_5651_1_535 g T) (ec24948_5651_1_613 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_535 g T) (ec24948_5651_1_613 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec24948_5651_1_535 g T) (ec24948_5651_1_613 g T)

theorem ec24948_5651_1_801 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g) ec24948_5651_1_106 (ec24948_5651_1_785 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g)

theorem ec24948_5651_1_803 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_106 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g)

theorem ec24948_5651_1_804 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_106 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g)

theorem ec24948_5651_1_805 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_769 g T) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5651_1_227 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_769 g T) ec24948_5651_1_227) b) d :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_59 (ec24948_5651_1_769 g T) ec24948_5651_1_227

@[reducible] noncomputable def ec24948_5651_1_806 :
    Nat :=
  Nat.mul (nat_lit 3) ec24948_5651_1_796

theorem ec24948_5651_1_818 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_812 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_812 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_9 (ec24948_5651_1_812 g)

theorem ec24948_5651_1_820 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_814 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_814 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_814 g T)

theorem ec24948_5651_1_821 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_815 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_815 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_815 g T)

theorem ec24948_5651_1_823 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_817 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_817 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_817 g T)

theorem ec24948_5651_1_833 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_828 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_828 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_828 g T)

theorem ec24948_5651_1_843 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {b b' c : Real}, @Eq.{1} Real (ec24948_5651_1_254 g T) (ec24948_5651_1_815 g T) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_815 g T) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_254 g T) b) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_35 (ec24948_5651_1_254 g T) (ec24948_5651_1_815 g T)

theorem ec24948_5651_1_875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T) ec24948_5651_1_41 (ec24948_5651_1_207 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T) ec24948_5651_1_41 (ec24948_5651_1_442 g T) (ec24948_5651_1_207 g T) (ec24948_5651_1_557 g T)

theorem ec24948_5651_1_903 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539 ec24948_5651_1_30 ec24948_5651_1_212 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec24948_5651_1_116 ec24948_5651_1_539 ec24948_5651_1_30 ec24948_5651_1_460 ec24948_5651_1_212 ec24948_5651_1_591

theorem ec24948_5651_1_909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_902 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_902 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_902 g T)

theorem ec24948_5651_1_910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_901 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_901 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_901 g T)

theorem ec24948_5651_1_911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_907 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_907 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_907 g T)

theorem ec24948_5651_1_922 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_917 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_917 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_917 g T)

@[reducible] noncomputable def ec24948_5651_1_924 :
    Nat :=
  Nat.add ec24948_5651_1_732 ec24948_5651_1_721

theorem ec24948_5651_1_927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_921 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5651_1_921 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_9 (ec24948_5651_1_921 g T)

@[reducible] noncomputable def ec24948_5651_1_930 :
    Nat :=
  Nat.add ec24948_5651_1_666 ec24948_5651_1_789

@[reducible] noncomputable def ec24948_5651_1_932 :
    Nat :=
  Nat.add ec24948_5651_1_779 ec24948_5651_1_699

@[reducible] noncomputable def ec24948_5651_1_937 :
    Nat :=
  Nat.add ec24948_5651_1_676 ec24948_5651_1_794

theorem ec24948_5651_1_939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5651_1_241 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226) ec24948_5651_1_241)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226) ec24948_5651_1_241) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_5651_1_478 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226 ec24948_5651_1_836

@[reducible] noncomputable def ec24948_5651_1_941 :
    Nat :=
  Nat.add ec24948_5651_1_748 ec24948_5651_1_754

theorem ec24948_5651_1_954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5651_1_260 g T) ec24948_5651_1_226) ec24948_5651_1_229) ec24948_5651_1_241) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5651_1_260 g T) ec24948_5651_1_226) ec24948_5651_1_229) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_22 ec24948_5651_1_229 ec24948_5651_1_241 ec24948_5651_1_229 (ec24948_5651_1_260 g T) ec24948_5651_1_226 ec24948_5651_1_835

@[reducible] noncomputable def ec24948_5651_1_956 :
    Nat :=
  Nat.add ec24948_5651_1_759 ec24948_5651_1_781

@[reducible] noncomputable def ec24948_5651_1_958 :
    Nat :=
  ec24948_5651_1_71 ec24948_5651_1_956

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


