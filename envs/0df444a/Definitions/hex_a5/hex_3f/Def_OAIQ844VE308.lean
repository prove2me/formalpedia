-- Prove2me | Definitions.hex_a5.hex_3f.Def_OAIQ844VE308
-- name    : OAIQ844VE308
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:00.862588+00:00
-- url     : https://prove2.me/theorems/a53f6c28-2c03-5729-8f13-916566f37469
-- title:
--   Definitions bundle OAIQ844VE308 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 602 declarations of OpenAI's Lean: 255 definitions and 347 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1004`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1009`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1019`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1020`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1024`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1025`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1026`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1031`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1036`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1040`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1046`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1049`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1050`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1054`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1057`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1058`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1060`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1063`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1066`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1070`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1071`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1072`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1074`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1077`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1078`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1079`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1081`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1082`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1089`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1092`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1094`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1095`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_4418_1_1101` and 215 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE296` and `OAIQ844VE297` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE320`, `OAIQ844VE325` and `OAIQ844VE328`.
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_74.hex_52.Def_OAIQ844VE296
import Definitions.hex_66.hex_df.Def_OAIQ844VE297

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
theorem ec27162_7006_1_2283 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2034 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1446 H B K)) (Nat.add ec27162_7006_1_779 ec27162_7006_1_945) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_7006_1_2034 A D κ H c B K S) (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1446 H B K) ec27162_7006_1_779 ec27162_7006_1_945 (ec27162_7006_1_2036 A D κ H c B K S ec27162_7006_1_68 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_837 A D κ H c S) (ec27162_7006_1_2203 A D κ H c B K S)) (ec27162_7006_1_2036 A D κ H c B K S ec27162_7006_1_606 (ec27162_7006_1_1446 H B K) (ec27162_7006_1_1946 A D κ H c B K S) (ec27162_7006_1_2151 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2366 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_504 A H) (ec27162_7006_1_315 A H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_800 ec27162_7006_1_818) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2039 A D κ H c B K S (ec27162_7006_1_504 A H) (ec27162_7006_1_315 A H) ec27162_7006_1_800 ec27162_7006_1_818 (ec27162_7006_1_2033 A D κ H c B K S ec27162_7006_1_119 (ec27162_7006_1_504 A H) (ec27162_7006_1_1175 A D κ H c S) (ec27162_7006_1_2199 A D κ H c B K S)) (ec27162_7006_1_2036 A D κ H c B K S ec27162_7006_1_216 (ec27162_7006_1_315 A H) (ec27162_7006_1_1381 A D κ H c S) (ec27162_7006_1_2193 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2367 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_800 ec27162_7006_1_818) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2366 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27162_7006_1_315 A H)).2

omit g in
theorem ec27162_7006_1_2388 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 1)) ec27162_7006_1_1178) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2040 A D κ H c B K S ec27162_7006_1_1178 Bool.false (nat_lit 1) (ec27162_7006_1_2367 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2446 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_1549 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1446 H B K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_879 ec27162_7006_1_1286) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2037 A D κ H c B K S (ec27162_7006_1_1549 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_1446 H B K)) ec27162_7006_1_879 ec27162_7006_1_1286 (ec27162_7006_1_2033 A D κ H c B K S ec27162_7006_1_450 (ec27162_7006_1_1549 A D κ H c B K S) (ec27162_7006_1_1808 A D κ H c B K S) (ec27162_7006_1_2179 A D κ H c B K S)) (ec27162_7006_1_2283 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2478 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_879 ec27162_7006_1_1286) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2446 A D κ H c B K S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec27162_7006_1_662 A D κ H c S) (ec27162_7006_1_1436 H B K)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec27162_7006_1_157 (ec27162_7006_1_1437 H B K) (ec27162_7006_1_1436 H B K) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_rules (ec27162_7006_1_1417 H B K)).1 (ec27162_7006_1_1967 H B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec27162_7006_1_1437 H B K) (ec27162_7006_1_1436 H B K) (ec27162_7006_1_1344 H B K))))

omit g in
theorem ec27162_7006_1_2494 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 1)) ec27162_7006_1_1482) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2040 A D κ H c B K S ec27162_7006_1_1482 Bool.false (nat_lit 1) (ec27162_7006_1_2478 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2696 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1346 ec27162_7006_1_1489) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2402 A D κ H c B K S (ec27162_7006_1_2494 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2708 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) ec27162_7006_1_1603 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_1728 ec27162_7006_1_1603) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2038 A D κ H c B K S ec27162_7006_1_1728 ec27162_7006_1_1603 Bool.false Bool.true (ec27162_7006_1_2696 A D κ H c B K S)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

@[reducible] noncomputable def ec24948_4418_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_106

@[reducible] noncomputable def ec24948_4418_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_106

theorem ec24948_4418_1_131 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_4418_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_4418_1_106 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec24948_4418_1_106

@[reducible] noncomputable def ec24948_4418_1_139 :
    Nat :=
  ec24948_4418_1_128 (nat_lit 1)

theorem ec24948_4418_1_146 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_4418_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_4418_1_106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec24948_4418_1_106

@[reducible] noncomputable def ec24948_4418_1_151 :
    Nat :=
  ec24948_4418_1_117 (nat_lit 1)

theorem ec24948_4418_1_152 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_4418_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec24948_4418_1_106

theorem ec24948_4418_1_159 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_4418_1_106), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 s ec24948_4418_1_106 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec24948_4418_1_106

@[reducible] noncomputable def ec24948_4418_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_153

@[reducible] noncomputable def ec24948_4418_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_153

@[reducible] noncomputable def ec24948_4418_1_193 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_4418_1_151

@[reducible] noncomputable def ec24948_4418_1_216 :
    Nat :=
  ec24948_4418_1_117 ec24948_4418_1_0

@[reducible] noncomputable def ec24948_4418_1_219 :
    Nat :=
  ec24948_4418_1_189 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_220 :
    Nat :=
  ec24948_4418_1_128 ec24948_4418_1_0

@[reducible] noncomputable def ec24948_4418_1_221 :
    Nat :=
  ec24948_4418_1_173 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_227 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_139

@[reducible] noncomputable def ec24948_4418_1_263 :
    Nat :=
  ec24948_4418_1_173 ec24948_4418_1_27

@[reducible] noncomputable def ec24948_4418_1_268 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_221

@[reducible] noncomputable def ec24948_4418_1_293 :
    Nat :=
  ec24948_4418_1_189 ec24948_4418_1_27

@[reducible] noncomputable def ec24948_4418_1_320 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999998)) ec24948_4418_1_227

@[reducible] noncomputable def ec24948_4418_1_327 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec24948_4418_1_227

@[reducible] noncomputable def ec24948_4418_1_332 :
    Nat :=
  ec24948_4418_1_189 ec24948_4418_1_91

@[reducible] noncomputable def ec24948_4418_1_337 :
    Nat :=
  ec24948_4418_1_173 ec24948_4418_1_91

@[reducible] noncomputable def ec24948_4418_1_373 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_263

@[reducible] noncomputable def ec24948_4418_1_375 :
    Nat → Nat :=
  Nat.add ec24948_4418_1_373

@[reducible] noncomputable def ec24948_4418_1_442 :
    Nat :=
  Nat.add ec24948_4418_1_193 ec24948_4418_1_220

@[reducible] noncomputable def ec24948_4418_1_468 :
    Nat :=
  Nat.add ec24948_4418_1_293 ec24948_4418_1_219

theorem ec24948_4418_1_499 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 (ec24948_4418_1_432 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_4418_1_106 (ec24948_4418_1_432 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_106 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_131 (ec24948_4418_1_432 g)

theorem ec24948_4418_1_502 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 (ec24948_4418_1_432 g) ec24948_4418_1_106 (ec24948_4418_1_432 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_159 (ec24948_4418_1_432 g)

theorem ec24948_4418_1_505 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 (ec24948_4418_1_432 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_4418_1_106 (ec24948_4418_1_432 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_106 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_146 (ec24948_4418_1_432 g)

@[reducible] noncomputable def ec24948_4418_1_546 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_537

@[reducible] noncomputable def ec24948_4418_1_547 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_537

@[reducible] noncomputable def ec24948_4418_1_557 :
    Nat :=
  ec24948_4418_1_546 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_559 :
    Nat :=
  ec24948_4418_1_547 (nat_lit 1)

theorem ec24948_4418_1_568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec24948_4418_1_553 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec24948_4418_1_553 g))) (ec24948_4418_1_553 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec24948_4418_1_553 g)

theorem ec24948_4418_1_570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec24948_4418_1_550 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec24948_4418_1_550 g))) (ec24948_4418_1_550 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec24948_4418_1_550 g)

theorem ec24948_4418_1_572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec24948_4418_1_553 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_4418_1_568 g).1

theorem ec24948_4418_1_573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec24948_4418_1_553 g))) (ec24948_4418_1_553 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_4418_1_568 g).2

theorem ec24948_4418_1_574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec24948_4418_1_550 g))) (ec24948_4418_1_550 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_4418_1_570 g).2

@[reducible] noncomputable def ec24948_4418_1_575 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_4418_1_559

@[reducible] noncomputable def ec24948_4418_1_576 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_16

@[reducible] noncomputable def ec24948_4418_1_578 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec24948_4418_1_557

@[reducible] noncomputable def ec24948_4418_1_581 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_557

@[reducible] noncomputable def ec24948_4418_1_588 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_16

@[reducible] noncomputable def ec24948_4418_1_592 :
    Nat → Nat :=
  Nat.add ec24948_4418_1_588

@[reducible] noncomputable def ec24948_4418_1_598 :
    Nat :=
  Nat.add ec24948_4418_1_468 ec24948_4418_1_337

@[reducible] noncomputable def ec24948_4418_1_599 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_90

@[reducible] noncomputable def ec24948_4418_1_606 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_90

theorem ec24948_4418_1_608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_567 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_567 g) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_4418_1_567 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_4418_1_567 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_567 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_567 g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_567 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_567 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_567 g) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_567 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_567 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_567 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec24948_4418_1_611 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65280409599998951422)) ec24948_4418_1_581

@[reducible] noncomputable def ec24948_4418_1_624 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_138

@[reducible] noncomputable def ec24948_4418_1_632 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_138

theorem ec24948_4418_1_638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_569 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_569 g) → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_4418_1_569 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_4418_1_569 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_569 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_569 g) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_569 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_569 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_569 g) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_569 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_569 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_60 T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_569 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_60 T)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)

@[reducible] noncomputable def ec24948_4418_1_641 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_223

@[reducible] noncomputable def ec24948_4418_1_646 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_223

theorem ec24948_4418_1_662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_569 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_569 g) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_569 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_569 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_569 g) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_569 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_60 T) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_60 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_569 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_60 T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_569 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_60 T)))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ (ec24948_4418_1_638 g T).2.2.2.2

@[reducible] noncomputable def ec24948_4418_1_673 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_297

@[reducible] noncomputable def ec24948_4418_1_675 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_297

@[reducible] noncomputable def ec24948_4418_1_690 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_353

@[reducible] noncomputable def ec24948_4418_1_695 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_353

@[reducible] noncomputable def ec24948_4418_1_696 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_4418_1_673

@[reducible] noncomputable def ec24948_4418_1_709 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_402

@[reducible] noncomputable def ec24948_4418_1_711 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_402

theorem ec24948_4418_1_726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec24948_4418_1_723 g))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec24948_4418_1_723 g))) (ec24948_4418_1_723 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec24948_4418_1_723 g)

theorem ec24948_4418_1_728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec24948_4418_1_723 g))) (ec24948_4418_1_723 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_4418_1_726 g).2

theorem ec24948_4418_1_729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec24948_4418_1_723 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_4418_1_726 g).1

@[reducible] noncomputable def ec24948_4418_1_732 :
    Nat :=
  Nat.mul (nat_lit 390) ec24948_4418_1_711

@[reducible] noncomputable def ec24948_4418_1_733 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_422

theorem ec24948_4418_1_735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_697 g T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_697 g T) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_4418_1_697 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec24948_4418_1_697 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_697 g T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_697 g T) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_697 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_697 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_697 g T) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_697 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_697 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_697 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)

@[reducible] noncomputable def ec24948_4418_1_737 :
    Nat :=
  Nat.add ec24948_4418_1_268 ec24948_4418_1_598

@[reducible] noncomputable def ec24948_4418_1_738 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_422

@[reducible] noncomputable def ec24948_4418_1_740 :
    Nat :=
  Nat.mul (nat_lit 100000) ec24948_4418_1_709

theorem ec24948_4418_1_749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec24948_4418_1_672 g) ec24948_4418_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_672 g) ec24948_4418_1_121) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec24948_4418_1_672 g) ec24948_4418_1_121

@[reducible] noncomputable def ec24948_4418_1_754 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_437

@[reducible] noncomputable def ec24948_4418_1_757 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_437

theorem ec24948_4418_1_761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_697 g T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_697 g T) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_697 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec24948_4418_1_697 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec24948_4418_1_697 g T) → @LE.le.{0} Real Real.instLE (ec24948_4418_1_697 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_697 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_697 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ (ec24948_4418_1_735 g T).2.2.2.2

@[reducible] noncomputable def ec24948_4418_1_765 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_470

@[reducible] noncomputable def ec24948_4418_1_768 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_470

@[reducible] noncomputable def ec24948_4418_1_776 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_483

@[reducible] noncomputable def ec24948_4418_1_780 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_483

@[reducible] noncomputable def ec24948_4418_1_795 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_491

@[reducible] noncomputable def ec24948_4418_1_798 :
    Nat :=
  ec24948_4418_1_546 ec24948_4418_1_491

@[reducible] noncomputable def ec24948_4418_1_803 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800

@[reducible] noncomputable def ec24948_4418_1_804 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800

@[reducible] noncomputable def ec24948_4418_1_812 :
    Nat :=
  ec24948_4418_1_547 ec24948_4418_1_518

@[reducible] noncomputable def ec24948_4418_1_822 :
    Nat :=
  ec24948_4418_1_804 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_828 :
    Nat :=
  ec24948_4418_1_803 (nat_lit 1)

@[reducible] noncomputable def ec24948_4418_1_838 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_4418_1_822

@[reducible] noncomputable def ec24948_4418_1_839 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_17

theorem ec24948_4418_1_840 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 ec24948_4418_1_772 ec24948_4418_1_106 ec24948_4418_1_772 :=
  ec24948_4418_1_159 ec24948_4418_1_772

@[reducible] noncomputable def ec24948_4418_1_841 :
    Nat :=
  Nat.mul (nat_lit 70) ec24948_4418_1_828

theorem ec24948_4418_1_847 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 ec24948_4418_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_4418_1_106 ec24948_4418_1_772) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_106 d) :=
  ec24948_4418_1_146 ec24948_4418_1_772

@[reducible] noncomputable def ec24948_4418_1_848 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_17

theorem ec24948_4418_1_849 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 ec24948_4418_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_4418_1_106 ec24948_4418_1_772) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_106 d) :=
  ec24948_4418_1_131 ec24948_4418_1_772

@[reducible] noncomputable def ec24948_4418_1_850 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec24948_4418_1_828

@[reducible] noncomputable def ec24948_4418_1_852 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_4418_1_828

@[reducible] noncomputable def ec24948_4418_1_859 :
    Nat :=
  Nat.mul (nat_lit 1) ec24948_4418_1_839

@[reducible] noncomputable def ec24948_4418_1_860 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_100

@[reducible] noncomputable def ec24948_4418_1_861 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_100

@[reducible] noncomputable def ec24948_4418_1_865 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_4418_1_848

@[reducible] noncomputable def ec24948_4418_1_868 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 50665470036234051155572817894)) ec24948_4418_1_852

@[reducible] noncomputable def ec24948_4418_1_872 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_140

@[reducible] noncomputable def ec24948_4418_1_874 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_140

@[reducible] noncomputable def ec24948_4418_1_882 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_198

@[reducible] noncomputable def ec24948_4418_1_886 :
    Nat :=
  ec24948_4418_1_592 ec24948_4418_1_557

@[reducible] noncomputable def ec24948_4418_1_887 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_198

theorem ec24948_4418_1_890 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 (ec24948_4418_1_432 g) ec24948_4418_1_0 ec24948_4418_1_275 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_152 (ec24948_4418_1_432 g) ec24948_4418_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_275 (ec24948_4418_1_502 g)

@[reducible] noncomputable def ec24948_4418_1_894 :
    Nat :=
  ec24948_4418_1_592 ec24948_4418_1_578

@[reducible] noncomputable def ec24948_4418_1_895 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_285

@[reducible] noncomputable def ec24948_4418_1_897 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_285

@[reducible] noncomputable def ec24948_4418_1_900 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_355

@[reducible] noncomputable def ec24948_4418_1_904 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_355

@[reducible] noncomputable def ec24948_4418_1_911 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_394

@[reducible] noncomputable def ec24948_4418_1_914 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_394

@[reducible] noncomputable def ec24948_4418_1_915 :
    Nat :=
  Nat.add ec24948_4418_1_575 ec24948_4418_1_632

@[reducible] noncomputable def ec24948_4418_1_925 :
    Nat :=
  Nat.mul (nat_lit 390) ec24948_4418_1_914

@[reducible] noncomputable def ec24948_4418_1_930 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_431

@[reducible] noncomputable def ec24948_4418_1_931 :
    Nat :=
  Nat.mul (nat_lit 300) ec24948_4418_1_911

@[reducible] noncomputable def ec24948_4418_1_933 :
    Nat :=
  Nat.add ec24948_4418_1_624 ec24948_4418_1_599

@[reducible] noncomputable def ec24948_4418_1_937 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_431

@[reducible] noncomputable def ec24948_4418_1_942 :
    Nat :=
  ec24948_4418_1_34 ec24948_4418_1_915

@[reducible] noncomputable def ec24948_4418_1_952 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_436

@[reducible] noncomputable def ec24948_4418_1_957 :
    Nat :=
  Nat.add ec24948_4418_1_606 ec24948_4418_1_646

@[reducible] noncomputable def ec24948_4418_1_958 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_436

@[reducible] noncomputable def ec24948_4418_1_962 :
    Nat :=
  ec24948_4418_1_34 ec24948_4418_1_933

@[reducible] noncomputable def ec24948_4418_1_964 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_471

@[reducible] noncomputable def ec24948_4418_1_965 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_471

@[reducible] noncomputable def ec24948_4418_1_967 :
    Nat :=
  ec24948_4418_1_34 ec24948_4418_1_957

@[reducible] noncomputable def ec24948_4418_1_972 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_488

@[reducible] noncomputable def ec24948_4418_1_973 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_488

@[reducible] noncomputable def ec24948_4418_1_976 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_510

@[reducible] noncomputable def ec24948_4418_1_980 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_510

@[reducible] noncomputable def ec24948_4418_1_982 :
    Nat :=
  Nat.add ec24948_4418_1_641 ec24948_4418_1_690

@[reducible] noncomputable def ec24948_4418_1_984 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_525

@[reducible] noncomputable def ec24948_4418_1_986 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_525

@[reducible] noncomputable def ec24948_4418_1_987 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_535

@[reducible] noncomputable def ec24948_4418_1_988 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_535

@[reducible] noncomputable def ec24948_4418_1_993 :
    Nat :=
  ec24948_4418_1_34 ec24948_4418_1_982

@[reducible] noncomputable def ec24948_4418_1_997 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_560

@[reducible] noncomputable def ec24948_4418_1_998 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_560

@[reducible] noncomputable def ec24948_4418_1_1004 :
    Nat :=
  Nat.add ec24948_4418_1_695 ec24948_4418_1_711

@[reducible] noncomputable def ec24948_4418_1_1009 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_582

@[reducible] noncomputable def ec24948_4418_1_1012 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_582

theorem ec24948_4418_1_1015 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24948_4418_1_553 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 300) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_4418_1_553 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 300) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_4418_1_477 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec24948_4418_1_452 Bool.false (nat_lit 300) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 300))))

theorem ec24948_4418_1_1018 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24948_4418_1_550 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 390) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_4418_1_550 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 390) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_4418_1_479 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.true (nat_lit 390) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec24948_4418_1_443 Bool.false (nat_lit 390) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 390))))

@[reducible] noncomputable def ec24948_4418_1_1019 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_600

@[reducible] noncomputable def ec24948_4418_1_1020 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_600

@[reducible] noncomputable def ec24948_4418_1_1024 :
    Nat :=
  ec24948_4418_1_34 ec24948_4418_1_1004

@[reducible] noncomputable def ec24948_4418_1_1025 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_621

@[reducible] noncomputable def ec24948_4418_1_1026 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_621

@[reducible] noncomputable def ec24948_4418_1_1031 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_648

@[reducible] noncomputable def ec24948_4418_1_1033 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_648

@[reducible] noncomputable def ec24948_4418_1_1036 :
    Nat :=
  Nat.add ec24948_4418_1_754 ec24948_4418_1_738

@[reducible] noncomputable def ec24948_4418_1_1037 :
    Nat :=
  Nat.add ec24948_4418_1_732 ec24948_4418_1_757

@[reducible] noncomputable def ec24948_4418_1_1039 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_682

@[reducible] noncomputable def ec24948_4418_1_1040 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_682

theorem ec24948_4418_1_1044 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_725 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec24948_4418_1_725 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_big g) (ec24948_4418_1_729 g)

theorem ec24948_4418_1_1045 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_725 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g) (ec24948_4418_1_729 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height_big g)

@[reducible] noncomputable def ec24948_4418_1_1046 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_700

@[reducible] noncomputable def ec24948_4418_1_1049 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_4418_1_1040

@[reducible] noncomputable def ec24948_4418_1_1050 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_700

theorem ec24948_4418_1_1051 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_4418_1_106 (ec24948_4418_1_432 g)) ec24948_4418_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_106 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_499 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (ec24948_4418_1_890 g)

@[reducible] noncomputable def ec24948_4418_1_1053 :
    Nat :=
  ec24948_4418_1_31 ec24948_4418_1_1036

@[reducible] noncomputable def ec24948_4418_1_1054 :
    Nat :=
  ec24948_4418_1_31 ec24948_4418_1_1037

@[reducible] noncomputable def ec24948_4418_1_1057 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_721

@[reducible] noncomputable def ec24948_4418_1_1058 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_721

@[reducible] noncomputable def ec24948_4418_1_1060 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_4418_1_1046

@[reducible] noncomputable def ec24948_4418_1_1062 :
    Nat :=
  Nat.add ec24948_4418_1_740 ec24948_4418_1_780

@[reducible] noncomputable def ec24948_4418_1_1063 :
    Nat :=
  Nat.add ec24948_4418_1_733 ec24948_4418_1_795

@[reducible] noncomputable def ec24948_4418_1_1065 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_739

@[reducible] noncomputable def ec24948_4418_1_1066 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_739

@[reducible] noncomputable def ec24948_4418_1_1070 :
    Nat :=
  ec24948_4418_1_31 ec24948_4418_1_1062

@[reducible] noncomputable def ec24948_4418_1_1071 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_760

@[reducible] noncomputable def ec24948_4418_1_1072 :
    Nat :=
  Nat.add ec24948_4418_1_776 ec24948_4418_1_765

@[reducible] noncomputable def ec24948_4418_1_1074 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_760

@[reducible] noncomputable def ec24948_4418_1_1077 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_766

@[reducible] noncomputable def ec24948_4418_1_1078 :
    Nat :=
  Nat.add ec24948_4418_1_768 ec24948_4418_1_798

@[reducible] noncomputable def ec24948_4418_1_1079 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_766

@[reducible] noncomputable def ec24948_4418_1_1081 :
    Nat :=
  ec24948_4418_1_31 ec24948_4418_1_1072

@[reducible] noncomputable def ec24948_4418_1_1082 :
    Nat :=
  Nat.mul (nat_lit 34359738368) ec24948_4418_1_1079

@[reducible] noncomputable def ec24948_4418_1_1089 :
    Nat :=
  ec24948_4418_1_803 ec24948_4418_1_775

@[reducible] noncomputable def ec24948_4418_1_1092 :
    Nat :=
  ec24948_4418_1_804 ec24948_4418_1_775

@[reducible] noncomputable def ec24948_4418_1_1094 :
    Nat :=
  ec24948_4418_1_31 ec24948_4418_1_1078

@[reducible] noncomputable def ec24948_4418_1_1095 :
    Nat :=
  Nat.add ec24948_4418_1_696 ec24948_4418_1_894

@[reducible] noncomputable def ec24948_4418_1_1101 :
    Nat :=
  Nat.add ec24948_4418_1_611 ec24948_4418_1_962

@[reducible] noncomputable def ec24948_4418_1_1111 :
    Nat :=
  Nat.add ec24948_4418_1_865 ec24948_4418_1_841

theorem ec24948_4418_1_1114 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec24948_4418_1_723 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100000) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_4418_1_723 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec24948_4418_1_609 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) Bool.false (nat_lit 100000) (nat_lit 1) (ec24948_4418_1_463 ec24948_4418_1_82 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))

@[reducible] noncomputable def ec24948_4418_1_1115 :
    Nat :=
  Nat.add ec24948_4418_1_812 ec24948_4418_1_886

@[reducible] noncomputable def ec24948_4418_1_1118 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1125899906842623)) ec24948_4418_1_1111

@[reducible] noncomputable def ec24948_4418_1_1121 :
    Nat :=
  Nat.add ec24948_4418_1_838 ec24948_4418_1_882

@[reducible] noncomputable def ec24948_4418_1_1122 :
    Nat :=
  Nat.add ec24948_4418_1_872 ec24948_4418_1_860

@[reducible] noncomputable def ec24948_4418_1_1124 :
    Nat :=
  Nat.add ec24948_4418_1_861 ec24948_4418_1_872

theorem ec24948_4418_1_1125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec24948_4418_1_638 g T).1 (ec24948_4418_1_572 g) (ec24948_4418_1_801 T hT)

theorem ec24948_4418_1_1126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec24948_4418_1_153 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)

@[reducible] noncomputable def ec24948_4418_1_1128 :
    Nat :=
  Nat.add ec24948_4418_1_895 ec24948_4418_1_850

theorem ec24948_4418_1_1130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_153 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)

theorem ec24948_4418_1_1131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_153 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)

theorem ec24948_4418_1_1132 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)

theorem ec24948_4418_1_1134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g) ec24948_4418_1_153 (ec24948_4418_1_1105 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)

@[reducible] noncomputable def ec24948_4418_1_1136 :
    Nat :=
  ec24948_4418_1_9 ec24948_4418_1_1121

theorem ec24948_4418_1_1137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1127 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1127 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1127 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_1127 g)

theorem ec24948_4418_1_1138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1127 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_4418_1_1127 g)

@[reducible] noncomputable def ec24948_4418_1_1139 :
    Nat :=
  ec24948_4418_1_54 ec24948_4418_1_1124

@[reducible] noncomputable def ec24948_4418_1_1141 :
    Nat :=
  Nat.add ec24948_4418_1_887 ec24948_4418_1_872

@[reducible] noncomputable def ec24948_4418_1_1146 :
    Nat :=
  Nat.add ec24948_4418_1_874 ec24948_4418_1_895

@[reducible] noncomputable def ec24948_4418_1_1147 :
    Nat :=
  ec24948_4418_1_9 ec24948_4418_1_1141

@[reducible] noncomputable def ec24948_4418_1_1151 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5066548721798348799)) ec24948_4418_1_1146

@[reducible] noncomputable def ec24948_4418_1_1168 :
    Nat :=
  Nat.add ec24948_4418_1_897 ec24948_4418_1_904

@[reducible] noncomputable def ec24948_4418_1_1171 :
    Nat :=
  ec24948_4418_1_33 ec24948_4418_1_1168

@[reducible] noncomputable def ec24948_4418_1_1172 :
    Nat :=
  Nat.add ec24948_4418_1_900 ec24948_4418_1_911

theorem ec24948_4418_1_1174 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1127 g) ec24948_4418_1_373 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1127 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1127 g) (Nat.add ec24948_4418_1_373 l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1137 g ec24948_4418_1_373

@[reducible] noncomputable def ec24948_4418_1_1178 :
    Nat :=
  ec24948_4418_1_33 ec24948_4418_1_1172

@[reducible] noncomputable def ec24948_4418_1_1183 :
    Nat :=
  Nat.add ec24948_4418_1_1063 ec24948_4418_1_675

@[reducible] noncomputable def ec24948_4418_1_1192 :
    Nat :=
  Nat.add ec24948_4418_1_988 ec24948_4418_1_859

@[reducible] noncomputable def ec24948_4418_1_1194 :
    Nat :=
  ec24948_4418_1_31 ec24948_4418_1_1183

@[reducible] noncomputable def ec24948_4418_1_1195 :
    Nat :=
  Nat.add ec24948_4418_1_958 ec24948_4418_1_930

@[reducible] noncomputable def ec24948_4418_1_1200 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1195

@[reducible] noncomputable def ec24948_4418_1_1202 :
    Nat :=
  Nat.add ec24948_4418_1_1031 ec24948_4418_1_850

@[reducible] noncomputable def ec24948_4418_1_1205 :
    Nat :=
  Nat.add ec24948_4418_1_964 ec24948_4418_1_972

@[reducible] noncomputable def ec24948_4418_1_1213 :
    Nat :=
  Nat.add ec24948_4418_1_1057 ec24948_4418_1_859

@[reducible] noncomputable def ec24948_4418_1_1215 :
    Nat :=
  Nat.add ec24948_4418_1_967 ec24948_4418_1_993

@[reducible] noncomputable def ec24948_4418_1_1219 :
    Nat :=
  Nat.add ec24948_4418_1_976 ec24948_4418_1_986

@[reducible] noncomputable def ec24948_4418_1_1220 :
    Nat :=
  Nat.add ec24948_4418_1_931 ec24948_4418_1_1019

@[reducible] noncomputable def ec24948_4418_1_1222 :
    Nat :=
  Nat.add ec24948_4418_1_1024 ec24948_4418_1_942

@[reducible] noncomputable def ec24948_4418_1_1225 :
    Nat :=
  Nat.add ec24948_4418_1_1082 ec24948_4418_1_828

theorem ec24948_4418_1_1227 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_4418_1_608 g).1 (ec24948_4418_1_570 g).1 (ec24948_4418_1_1045 g)

@[reducible] noncomputable def ec24948_4418_1_1229 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1220

theorem ec24948_4418_1_1230 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_4418_1_106 ec24948_4418_1_772 ec24948_4418_1_0 ec24948_4418_1_275 :=
  ec24948_4418_1_152 ec24948_4418_1_772 ec24948_4418_1_0 ec24948_4418_1_610 ec24948_4418_1_275 ec24948_4418_1_840

theorem ec24948_4418_1_1232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_569 g) (ec24948_4418_1_60 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_569 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_60 T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec24948_4418_1_662 g T).2.2.2.2.2.2.1 (ec24948_4418_1_1125 g T hT)

@[reducible] noncomputable def ec24948_4418_1_1233 :
    Nat :=
  ec24948_4418_1_51 ec24948_4418_1_1225

@[reducible] noncomputable def ec24948_4418_1_1236 :
    Nat :=
  Nat.add ec24948_4418_1_1020 ec24948_4418_1_980

theorem ec24948_4418_1_1238 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec24948_4418_1_339 g T) (ec24948_4418_1_1207 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_339 g T) (ec24948_4418_1_1207 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec24948_4418_1_339 g T) (ec24948_4418_1_1207 g T a)

@[reducible] noncomputable def ec24948_4418_1_1240 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1236

@[reducible] noncomputable def ec24948_4418_1_1241 :
    Nat :=
  Nat.add ec24948_4418_1_997 ec24948_4418_1_1009

@[reducible] noncomputable def ec24948_4418_1_1242 :
    Nat :=
  Nat.add ec24948_4418_1_1026 ec24948_4418_1_984

@[reducible] noncomputable def ec24948_4418_1_1249 :
    Nat :=
  Nat.add ec24948_4418_1_1092 ec24948_4418_1_925

@[reducible] noncomputable def ec24948_4418_1_1250 :
    Nat :=
  Nat.add ec24948_4418_1_1065 ec24948_4418_1_973

@[reducible] noncomputable def ec24948_4418_1_1253 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1249

@[reducible] noncomputable def ec24948_4418_1_1254 :
    Nat :=
  Nat.add ec24948_4418_1_868 ec24948_4418_1_1118

@[reducible] noncomputable def ec24948_4418_1_1260 :
    Nat :=
  Nat.add ec24948_4418_1_1039 ec24948_4418_1_1050

@[reducible] noncomputable def ec24948_4418_1_1262 :
    Nat :=
  Nat.add ec24948_4418_1_1053 ec24948_4418_1_1054

theorem ec24948_4418_1_1268 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_567 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_567 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_4418_1_608 g).2.2.2.2.2.2.2.2.2.2.1 (ec24948_4418_1_1227 g)

@[reducible] noncomputable def ec24948_4418_1_1272 :
    Nat :=
  Nat.add ec24948_4418_1_1074 ec24948_4418_1_1077

@[reducible] noncomputable def ec24948_4418_1_1273 :
    Nat :=
  Nat.add ec24948_4418_1_1066 ec24948_4418_1_1089

@[reducible] noncomputable def ec24948_4418_1_1275 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1273

@[reducible] noncomputable def ec24948_4418_1_1280 :
    Nat :=
  Nat.add ec24948_4418_1_937 ec24948_4418_1_1192

@[reducible] noncomputable def ec24948_4418_1_1281 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1280

@[reducible] noncomputable def ec24948_4418_1_1282 :
    Nat :=
  Nat.add ec24948_4418_1_1095 ec24948_4418_1_1101

@[reducible] noncomputable def ec24948_4418_1_1284 :
    Nat :=
  Nat.add ec24948_4418_1_1070 ec24948_4418_1_1115

@[reducible] noncomputable def ec24948_4418_1_1285 :
    Nat :=
  Nat.add ec24948_4418_1_1060 ec24948_4418_1_1128

@[reducible] noncomputable def ec24948_4418_1_1287 :
    Nat :=
  Nat.add ec24948_4418_1_1071 ec24948_4418_1_1122

@[reducible] noncomputable def ec24948_4418_1_1288 :
    Nat :=
  ec24948_4418_1_54 ec24948_4418_1_1285

@[reducible] noncomputable def ec24948_4418_1_1290 :
    Nat :=
  Nat.add ec24948_4418_1_1205 ec24948_4418_1_952

@[reducible] noncomputable def ec24948_4418_1_1291 :
    Nat :=
  ec24948_4418_1_54 ec24948_4418_1_1287

@[reducible] noncomputable def ec24948_4418_1_1292 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1290

@[reducible] noncomputable def ec24948_4418_1_1296 :
    Nat :=
  Nat.add ec24948_4418_1_1219 ec24948_4418_1_965

@[reducible] noncomputable def ec24948_4418_1_1297 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1296

@[reducible] noncomputable def ec24948_4418_1_1301 :
    Nat :=
  Nat.add ec24948_4418_1_1012 ec24948_4418_1_1213

@[reducible] noncomputable def ec24948_4418_1_1302 :
    Nat :=
  Nat.add ec24948_4418_1_1049 ec24948_4418_1_1202

@[reducible] noncomputable def ec24948_4418_1_1303 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1301

@[reducible] noncomputable def ec24948_4418_1_1305 :
    Nat :=
  ec24948_4418_1_54 ec24948_4418_1_1302

@[reducible] noncomputable def ec24948_4418_1_1306 :
    Nat :=
  Nat.add ec24948_4418_1_1094 ec24948_4418_1_1194

@[reducible] noncomputable def ec24948_4418_1_1308 :
    Nat :=
  Nat.add ec24948_4418_1_987 ec24948_4418_1_1241

@[reducible] noncomputable def ec24948_4418_1_1310 :
    Nat :=
  Nat.add ec24948_4418_1_998 ec24948_4418_1_1242

@[reducible] noncomputable def ec24948_4418_1_1311 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1308

@[reducible] noncomputable def ec24948_4418_1_1312 :
    Nat :=
  Nat.add ec24948_4418_1_1147 ec24948_4418_1_1151

@[reducible] noncomputable def ec24948_4418_1_1313 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1310

theorem ec24948_4418_1_1316 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec24948_4418_1_735 g T).1 (ec24948_4418_1_1125 g T hT) (ec24948_4418_1_1045 g)

@[reducible] noncomputable def ec24948_4418_1_1317 :
    Nat :=
  Nat.add ec24948_4418_1_1178 ec24948_4418_1_1136

@[reducible] noncomputable def ec24948_4418_1_1319 :
    Nat :=
  Nat.add ec24948_4418_1_1058 ec24948_4418_1_1250

@[reducible] noncomputable def ec24948_4418_1_1320 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1319

@[reducible] noncomputable def ec24948_4418_1_1321 :
    Nat :=
  Nat.add ec24948_4418_1_1025 ec24948_4418_1_1260

@[reducible] noncomputable def ec24948_4418_1_1322 :
    Nat :=
  ec24948_4418_1_22 ec24948_4418_1_1321

@[reducible] noncomputable def ec24948_4418_1_1326 :
    Nat :=
  Nat.add ec24948_4418_1_1033 ec24948_4418_1_1272

@[reducible] noncomputable def ec24948_4418_1_1330 :
    Nat :=
  ec24948_4418_1_54 ec24948_4418_1_1326

theorem ec24948_4418_1_1334 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_4418_1_697 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec24948_4418_1_697 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.height g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec24948_4418_1_761 g T).2.2.2.2.2.2.1 (ec24948_4418_1_1316 g T hT)

@[reducible] noncomputable def ec24948_4418_1_1335 :
    Nat :=
  Nat.add ec24948_4418_1_1215 ec24948_4418_1_1222

@[reducible] noncomputable def ec24948_4418_1_1336 :
    Nat :=
  Nat.add ec24948_4418_1_1081 ec24948_4418_1_1284

@[reducible] noncomputable def ec24948_4418_1_1337 :
    Nat :=
  Nat.add ec24948_4418_1_1240 ec24948_4418_1_1229

@[reducible] noncomputable def ec24948_4418_1_1342 :
    Nat :=
  Nat.add ec24948_4418_1_1233 ec24948_4418_1_1254

theorem ec24948_4418_1_1343 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g) ec24948_4418_1_91 (ec24948_4418_1_824 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1132 g ec24948_4418_1_91 (ec24948_4418_1_786 g) (ec24948_4418_1_824 g) (ec24948_4418_1_1134 g)

theorem ec24948_4418_1_1344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_786 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_153 ec24948_4418_1_91) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1130 g ec24948_4418_1_91 (ec24948_4418_1_786 g) (ec24948_4418_1_824 g) (ec24948_4418_1_1134 g)

@[reducible] noncomputable def ec24948_4418_1_1355 :
    Nat :=
  Nat.add ec24948_4418_1_1139 ec24948_4418_1_1312

@[reducible] noncomputable def ec24948_4418_1_1357 :
    Nat :=
  Nat.add ec24948_4418_1_1171 ec24948_4418_1_1317

@[reducible] noncomputable def ec24948_4418_1_1362 :
    Nat :=
  Nat.add ec24948_4418_1_1253 ec24948_4418_1_1297

theorem ec24948_4418_1_1365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)

theorem ec24948_4418_1_1367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a)

theorem ec24948_4418_1_1370 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1366 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1366 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1366 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_1366 g T a)

theorem ec24948_4418_1_1371 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1366 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1366 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_1366 g T a)

theorem ec24948_4418_1_1372 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1366 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1366 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1366 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_1366 g T a)

@[reducible] noncomputable def ec24948_4418_1_1375 :
    Nat :=
  Nat.add ec24948_4418_1_1262 ec24948_4418_1_1306

@[reducible] noncomputable def ec24948_4418_1_1378 :
    Nat :=
  Nat.add ec24948_4418_1_1311 ec24948_4418_1_1281

@[reducible] noncomputable def ec24948_4418_1_1384 :
    Nat :=
  Nat.add ec24948_4418_1_1305 ec24948_4418_1_1303

@[reducible] noncomputable def ec24948_4418_1_1385 :
    Nat :=
  Nat.add ec24948_4418_1_1320 ec24948_4418_1_1288

@[reducible] noncomputable def ec24948_4418_1_1386 :
    Nat :=
  Nat.add ec24948_4418_1_1330 ec24948_4418_1_1275

theorem ec24948_4418_1_1388 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g) ec24948_4418_1_27 ec24948_4418_1_288 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1132 g ec24948_4418_1_27 (ec24948_4418_1_672 g) ec24948_4418_1_288 (ec24948_4418_1_1343 g)

@[reducible] noncomputable def ec24948_4418_1_1390 :
    Nat :=
  Nat.add ec24948_4418_1_1282 ec24948_4418_1_1335

@[reducible] noncomputable def ec24948_4418_1_1391 :
    Nat :=
  Nat.add ec24948_4418_1_1322 ec24948_4418_1_1313

theorem ec24948_4418_1_1395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_537 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)

theorem ec24948_4418_1_1396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_537 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)

theorem ec24948_4418_1_1397 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261121638530664628236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261121638530664628236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261121638530664628236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)

theorem ec24948_4418_1_1399 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_537 (ec24948_4418_1_1392 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)

theorem ec24948_4418_1_1400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_1398 g)

theorem ec24948_4418_1_1401 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_4418_1_1398 g)

theorem ec24948_4418_1_1402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_1398 g)

theorem ec24948_4418_1_1403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_1398 g)

theorem ec24948_4418_1_1404 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_1398 g)

theorem ec24948_4418_1_1405 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_1398 g)

theorem ec24948_4418_1_1406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_4418_1_1398 g)

theorem ec24948_4418_1_1411 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (ec24948_4418_1_672 g) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_672 g) y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_4418_1_1398 g) (ec24948_4418_1_672 g)

@[reducible] noncomputable def ec24948_4418_1_1412 :
    Nat :=
  Nat.add ec24948_4418_1_1291 ec24948_4418_1_1362

theorem ec24948_4418_1_1415 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec24948_4418_1_153 (ec24948_4418_1_1105 g)) ec24948_4418_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_153 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1131 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec24948_4418_1_1388 g)

@[reducible] noncomputable def ec24948_4418_1_1418 :
    Nat :=
  Nat.add ec24948_4418_1_1200 ec24948_4418_1_1391

@[reducible] noncomputable def ec24948_4418_1_1434 :
    Nat :=
  Nat.add ec24948_4418_1_1342 ec24948_4418_1_1355

@[reducible] noncomputable def ec24948_4418_1_1436 :
    Nat :=
  Nat.add ec24948_4418_1_1292 ec24948_4418_1_1385

@[reducible] noncomputable def ec24948_4418_1_1441 :
    Nat :=
  Nat.add ec24948_4418_1_1336 ec24948_4418_1_1375

@[reducible] noncomputable def ec24948_4418_1_1445 :
    Nat :=
  Nat.add ec24948_4418_1_1337 ec24948_4418_1_1386

@[reducible] noncomputable def ec24948_4418_1_1452 :
    Nat :=
  Nat.add ec24948_4418_1_1378 ec24948_4418_1_1384

theorem ec24948_4418_1_1453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1127 g) (Nat.add (nat_lit 0) ec24948_4418_1_263) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_1127 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_672 g) (nat_lit 0) ec24948_4418_1_263 (ec24948_4418_1_1138 g) (ec24948_4418_1_1131 g ec24948_4418_1_27 (ec24948_4418_1_672 g) ec24948_4418_1_288 (ec24948_4418_1_1343 g)) (ec24948_4418_1_1227 g)

@[reducible] noncomputable def ec24948_4418_1_1462 :
    Nat :=
  Nat.add ec24948_4418_1_1357 ec24948_4418_1_1445

theorem ec24948_4418_1_1465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) ec24948_4418_1_150 (ec24948_4418_1_1295 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1365 g T a ec24948_4418_1_150 (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1295 g T a) (ec24948_4418_1_1367 g T a)

theorem ec24948_4418_1_1468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)

theorem ec24948_4418_1_1469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)

theorem ec24948_4418_1_1470 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)

theorem ec24948_4418_1_1471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 261357568130760048668) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 261357568130760048668) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 261357568130760048668) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)

theorem ec24948_4418_1_1473 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_1472 g T a)

theorem ec24948_4418_1_1474 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_4418_1_1472 g T a)

theorem ec24948_4418_1_1475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_4418_1_1472 g T a)

theorem ec24948_4418_1_1476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_4418_1_1472 g T a)

theorem ec24948_4418_1_1477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_1472 g T a)

theorem ec24948_4418_1_1478 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_1472 g T a)

theorem ec24948_4418_1_1479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_1472 g T a)

theorem ec24948_4418_1_1480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_4418_1_1472 g T a)

theorem ec24948_4418_1_1481 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_1472 g T a)

theorem ec24948_4418_1_1482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1472 g T a) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1472 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_4418_1_1472 g T a)

@[reducible] noncomputable def ec24948_4418_1_1483 :
    Nat :=
  Nat.add ec24948_4418_1_1412 ec24948_4418_1_1436

theorem ec24948_4418_1_1487 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_610 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec24948_4418_1_106 ec24948_4418_1_772 (Nat.add ec24948_4418_1_327 ec24948_4418_1_442) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_610 (nat_lit 0) ec24948_4418_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec24948_4418_1_843) (ec24948_4418_1_847 ec24948_4418_1_0 ec24948_4418_1_610 ec24948_4418_1_275 ec24948_4418_1_840) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec24948_4418_1_843 ec24948_4418_1_327 ec24948_4418_1_442 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec24948_4418_1_843 ec24948_4418_1_227 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec24948_4418_1_843 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 (nat_lit 0) ec24948_4418_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec24948_4418_1_843) (ec24948_4418_1_849 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec24948_4418_1_1230) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec24948_4418_1_843 ec24948_4418_1_192 ec24948_4418_1_610 ec24948_4418_1_193 ec24948_4418_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec24948_4418_1_843 ec24948_4418_1_121 ec24948_4418_1_151 (nat_lit 10000000000) (ec24948_4418_1_847 (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec24948_4418_1_1230)) (ec24948_4418_1_849 ec24948_4418_1_0 ec24948_4418_1_610 ec24948_4418_1_275 ec24948_4418_1_840) ec24948_4418_1_956))

theorem ec24948_4418_1_1489 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_1487 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec24948_4418_1_1490 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1489 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g)

@[reducible] noncomputable def ec24948_4418_1_1493 :
    Nat :=
  Nat.add ec24948_4418_1_1418 ec24948_4418_1_1452

theorem ec24948_4418_1_1495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_518 (ec24948_4418_1_1380 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_518 (ec24948_4418_1_786 g) (ec24948_4418_1_1380 g) (ec24948_4418_1_1399 g)

theorem ec24948_4418_1_1498 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec24948_4418_1_240 (ec24948_4418_1_1360 g T a) ec24948_4418_1_88 (ec24948_4418_1_1251 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1365 g T a ec24948_4418_1_88 (ec24948_4418_1_773 g T) (ec24948_4418_1_1251 g T a) (ec24948_4418_1_1465 g T a)

theorem ec24948_4418_1_1499 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)

theorem ec24948_4418_1_1501 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)

theorem ec24948_4418_1_1502 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)

theorem ec24948_4418_1_1503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 202661880325395441691027046400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 202661880325395441691027046400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 202661880325395441691027046400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)

theorem ec24948_4418_1_1505 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_1500 g T a)

theorem ec24948_4418_1_1506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_1500 g T a)

theorem ec24948_4418_1_1507 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_4418_1_1500 g T a)

theorem ec24948_4418_1_1508 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_1500 g T a)

theorem ec24948_4418_1_1509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_1500 g T a)

theorem ec24948_4418_1_1510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_4418_1_1500 g T a)

theorem ec24948_4418_1_1511 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_4418_1_1500 g T a)

@[reducible] noncomputable def ec24948_4418_1_1514 :
    Nat :=
  Nat.add ec24948_4418_1_1434 ec24948_4418_1_1462

theorem ec24948_4418_1_1515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) ec24948_4418_1_121 ec24948_4418_1_828 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec24948_4418_1_121) (Nat.mul n ec24948_4418_1_828) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1510 g T a ec24948_4418_1_121 ec24948_4418_1_828

theorem ec24948_4418_1_1516 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1127 g) (Nat.add ec24948_4418_1_468 ec24948_4418_1_337) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_4418_1_1127 g) (ec24948_4418_1_752 g) (ec24948_4418_1_786 g) ec24948_4418_1_468 ec24948_4418_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_4418_1_1127 g) (ec24948_4418_1_672 g) ec24948_4418_1_121 ec24948_4418_1_293 ec24948_4418_1_219 (ec24948_4418_1_1130 g ec24948_4418_1_27 (ec24948_4418_1_672 g) ec24948_4418_1_288 (ec24948_4418_1_1343 g)) (ec24948_4418_1_1130 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec24948_4418_1_1388 g))) (ec24948_4418_1_1131 g ec24948_4418_1_91 (ec24948_4418_1_786 g) (ec24948_4418_1_824 g) (ec24948_4418_1_1134 g)) (ec24948_4418_1_749 g)

theorem ec24948_4418_1_1520 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_491 (ec24948_4418_1_1376 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_491 (ec24948_4418_1_72 g) (ec24948_4418_1_1376 g) (ec24948_4418_1_1495 g)

@[reducible] noncomputable def ec24948_4418_1_1521 :
    Nat :=
  Nat.add ec24948_4418_1_1483 ec24948_4418_1_1493

theorem ec24948_4418_1_1523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_483 (ec24948_4418_1_1352 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_483 (ec24948_4418_1_723 g) (ec24948_4418_1_1352 g) (ec24948_4418_1_1520 g)

theorem ec24948_4418_1_1524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_644 (ec24948_4418_1_1463 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_644 (ec24948_4418_1_116 T) (ec24948_4418_1_1463 g T a) (ec24948_4418_1_1470 g T a)

theorem ec24948_4418_1_1527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_470 (ec24948_4418_1_1333 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_470 (ec24948_4418_1_747 g) (ec24948_4418_1_1333 g) (ec24948_4418_1_1523 g)

theorem ec24948_4418_1_1528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_786 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1126 g (ec24948_4418_1_375 ec24948_4418_1_737) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_786 g) (nat_lit 0) ec24948_4418_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_4418_1_1127 g)) (ec24948_4418_1_1344 g) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_4418_1_1174 g ec24948_4418_1_737 Bool.true Bool.false (ec24948_4418_1_1453 g) (ec24948_4418_1_1137 g ec24948_4418_1_268 ec24948_4418_1_598 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_4418_1_1127 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 (nat_lit 0) ec24948_4418_1_221 (ec24948_4418_1_1138 g) (ec24948_4418_1_1415 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec24948_4418_1_1516 g)))

theorem ec24948_4418_1_1529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_437 (ec24948_4418_1_1314 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_437 (ec24948_4418_1_550 g) (ec24948_4418_1_1314 g) (ec24948_4418_1_1527 g)

theorem ec24948_4418_1_1530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_775 (ec24948_4418_1_1496 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_775 (ec24948_4418_1_550 g) (ec24948_4418_1_1496 g T a) (ec24948_4418_1_1502 g T a)

theorem ec24948_4418_1_1532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_422 (ec24948_4418_1_1276 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_422 (ec24948_4418_1_594 g) (ec24948_4418_1_1276 g) (ec24948_4418_1_1529 g)

theorem ec24948_4418_1_1533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_628 (ec24948_4418_1_1459 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_628 (ec24948_4418_1_596 g) (ec24948_4418_1_1459 g T a) (ec24948_4418_1_1524 g T a)

theorem ec24948_4418_1_1535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_537 ec24948_4418_1_402) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1396 g ec24948_4418_1_402 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1261 g) (ec24948_4418_1_1532 g)

theorem ec24948_4418_1_1536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_402 (ec24948_4418_1_1261 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_402 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1261 g) (ec24948_4418_1_1532 g)

theorem ec24948_4418_1_1537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_353 (ec24948_4418_1_1246 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_353 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1246 g) (ec24948_4418_1_1536 g)

theorem ec24948_4418_1_1539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_297 (ec24948_4418_1_1119 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_297 (ec24948_4418_1_692 g) (ec24948_4418_1_1119 g) (ec24948_4418_1_1537 g)

theorem ec24948_4418_1_1540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_607 (ec24948_4418_1_1454 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_607 (ec24948_4418_1_1207 g T a) (ec24948_4418_1_1454 g T a) (ec24948_4418_1_1533 g T a)

theorem ec24948_4418_1_1542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_223 (ec24948_4418_1_1096 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_223 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1096 g) (ec24948_4418_1_1539 g)

theorem ec24948_4418_1_1543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_766 (ec24948_4418_1_1494 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_766 (ec24948_4418_1_863 g) (ec24948_4418_1_1494 g T a) (ec24948_4418_1_1530 g T a)

theorem ec24948_4418_1_1545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1194 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1094 ec24948_4418_1_1194) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1094 ec24948_4418_1_1194 Bool.false Bool.false (ec24948_4418_1_1403 g ec24948_4418_1_1078 Bool.false (nat_lit 65535) (ec24948_4418_1_1401 g (ec24948_4418_1_747 g) (ec24948_4418_1_72 g) ec24948_4418_1_768 ec24948_4418_1_798 (ec24948_4418_1_1395 g ec24948_4418_1_470 (ec24948_4418_1_747 g) (ec24948_4418_1_1333 g) (ec24948_4418_1_1523 g)) (ec24948_4418_1_1396 g ec24948_4418_1_491 (ec24948_4418_1_72 g) (ec24948_4418_1_1376 g) (ec24948_4418_1_1495 g)) (ec24948_4418_1_1044 g)))

theorem ec24948_4418_1_1546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_594 g) (ec24948_4418_1_72 g))) (Nat.add ec24948_4418_1_733 ec24948_4418_1_795) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec24948_4418_1_1398 g) (ec24948_4418_1_594 g) (ec24948_4418_1_72 g) ec24948_4418_1_733 ec24948_4418_1_795 (ec24948_4418_1_1395 g ec24948_4418_1_422 (ec24948_4418_1_594 g) (ec24948_4418_1_1276 g) (ec24948_4418_1_1529 g)) (ec24948_4418_1_1395 g ec24948_4418_1_491 (ec24948_4418_1_72 g) (ec24948_4418_1_1376 g) (ec24948_4418_1_1495 g))

theorem ec24948_4418_1_1547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1072) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_1072 Bool.false (nat_lit 65535) (ec24948_4418_1_1406 g (ec24948_4418_1_723 g) (ec24948_4418_1_747 g) ec24948_4418_1_776 ec24948_4418_1_765 (ec24948_4418_1_1395 g ec24948_4418_1_483 (ec24948_4418_1_723 g) (ec24948_4418_1_1352 g) (ec24948_4418_1_1520 g)) (ec24948_4418_1_1396 g ec24948_4418_1_470 (ec24948_4418_1_747 g) (ec24948_4418_1_1333 g) (ec24948_4418_1_1523 g)) (ec24948_4418_1_728 g))

theorem ec24948_4418_1_1548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_690 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_641 ec24948_4418_1_690) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1401 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec24948_4418_1_641 ec24948_4418_1_690 (ec24948_4418_1_1395 g ec24948_4418_1_223 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1096 g) (ec24948_4418_1_1539 g))

theorem ec24948_4418_1_1551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_610) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_537 ec24948_4418_1_138) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1395 g ec24948_4418_1_138 ec24948_4418_1_610 (ec24948_4418_1_889 g) (ec24948_4418_1_1542 g)

theorem ec24948_4418_1_1552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) ec24948_4418_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_537 ec24948_4418_1_138) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1396 g ec24948_4418_1_138 ec24948_4418_1_610 (ec24948_4418_1_889 g) (ec24948_4418_1_1542 g)

theorem ec24948_4418_1_1553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_138 (ec24948_4418_1_889 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_138 ec24948_4418_1_610 (ec24948_4418_1_889 g) (ec24948_4418_1_1542 g)

theorem ec24948_4418_1_1555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (ec24948_4418_1_685 g ec24948_4418_1_178) ec24948_4418_1_894 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_692 g)) (ec24948_4418_1_685 g ec24948_4418_1_178) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_696 ec24948_4418_1_894) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1402 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_692 g)) (ec24948_4418_1_685 g ec24948_4418_1_178) ec24948_4418_1_696 ec24948_4418_1_894 (ec24948_4418_1_1404 g (ec24948_4418_1_692 g) ec24948_4418_1_673 (nat_lit 65536) (ec24948_4418_1_1395 g ec24948_4418_1_297 (ec24948_4418_1_692 g) (ec24948_4418_1_1119 g) (ec24948_4418_1_1537 g)))

theorem ec24948_4418_1_1557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (ec24948_4418_1_692 g) ec24948_4418_1_675 → @Eq.{1} Real (ec24948_4418_1_692 g) (ec24948_4418_1_645 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1063 ec24948_4418_1_675) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1406 g (ec24948_4418_1_645 g) (ec24948_4418_1_692 g) ec24948_4418_1_1063 ec24948_4418_1_675 (ec24948_4418_1_1546 g)

theorem ec24948_4418_1_1558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_90 (ec24948_4418_1_823 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_90 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_823 g) (ec24948_4418_1_1553 g)

theorem ec24948_4418_1_1559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_537 ec24948_4418_1_90) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1396 g ec24948_4418_1_90 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_823 g) (ec24948_4418_1_1553 g)

theorem ec24948_4418_1_1560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_537 ec24948_4418_1_90) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1395 g ec24948_4418_1_90 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_823 g) (ec24948_4418_1_1553 g)

theorem ec24948_4418_1_1561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_599 → @LE.le.{0} Real Real.instLE ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_624 ec24948_4418_1_599) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1401 g ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec24948_4418_1_624 ec24948_4418_1_599 (ec24948_4418_1_1551 g)

theorem ec24948_4418_1_1562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1284 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1081 ec24948_4418_1_1284) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1081 ec24948_4418_1_1284 Bool.false Bool.false (ec24948_4418_1_1547 g)

theorem ec24948_4418_1_1569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_339 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_584) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_584 (ec24948_4418_1_339 g T) (ec24948_4418_1_1451 g T a) (ec24948_4418_1_1540 g T a)

theorem ec24948_4418_1_1570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_584 (ec24948_4418_1_1451 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_584 (ec24948_4418_1_339 g T) (ec24948_4418_1_1451 g T a) (ec24948_4418_1_1540 g T a)

theorem ec24948_4418_1_1571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (ec24948_4418_1_672 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_537 ec24948_4418_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1396 g ec24948_4418_1_16 (ec24948_4418_1_672 g) ec24948_4418_1_300 (ec24948_4418_1_1558 g)

theorem ec24948_4418_1_1572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_672 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_537 ec24948_4418_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1395 g ec24948_4418_1_16 (ec24948_4418_1_672 g) ec24948_4418_1_300 (ec24948_4418_1_1558 g)

theorem ec24948_4418_1_1573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) ec24948_4418_1_16 ec24948_4418_1_300 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1397 g ec24948_4418_1_16 (ec24948_4418_1_672 g) ec24948_4418_1_300 (ec24948_4418_1_1558 g)

theorem ec24948_4418_1_1574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_646 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_606 ec24948_4418_1_646) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1401 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_606 ec24948_4418_1_646 (ec24948_4418_1_1560 g)

theorem ec24948_4418_1_1584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_537 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1395 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 261121638530664628236)) (ec24948_4418_1_1573 g)

theorem ec24948_4418_1_1585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) ec24948_4418_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_537 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1396 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 261121638530664628236)) (ec24948_4418_1_1573 g)

theorem ec24948_4418_1_1587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_672 g))) (Nat.mul (nat_lit 2) ec24948_4418_1_576) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1404 g (ec24948_4418_1_672 g) ec24948_4418_1_576 (nat_lit 2) (ec24948_4418_1_1572 g)

theorem ec24948_4418_1_1588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) ec24948_4418_1_121 ec24948_4418_1_557 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_672 g) ec24948_4418_1_121) (Nat.add ec24948_4418_1_588 ec24948_4418_1_557) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1411 g ec24948_4418_1_121 ec24948_4418_1_588 ec24948_4418_1_557 (ec24948_4418_1_1571 g)

theorem ec24948_4418_1_1589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) ec24948_4418_1_178 ec24948_4418_1_578 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_672 g) ec24948_4418_1_178) (Nat.add ec24948_4418_1_588 ec24948_4418_1_578) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1411 g ec24948_4418_1_178 ec24948_4418_1_588 ec24948_4418_1_578 (ec24948_4418_1_1571 g)

theorem ec24948_4418_1_1591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec24948_4418_1_723 g) (ec24948_4418_1_71 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_740 ec24948_4418_1_780) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1406 g (ec24948_4418_1_71 g) (ec24948_4418_1_723 g) ec24948_4418_1_740 ec24948_4418_1_780 (ec24948_4418_1_1404 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_709 (nat_lit 100000) (ec24948_4418_1_1395 g ec24948_4418_1_402 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1261 g) (ec24948_4418_1_1532 g))) (ec24948_4418_1_1396 g ec24948_4418_1_483 (ec24948_4418_1_723 g) (ec24948_4418_1_1352 g) (ec24948_4418_1_1520 g))

theorem ec24948_4418_1_1592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_740 ec24948_4418_1_780) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1591 g (ec24948_4418_1_1114 g)

theorem ec24948_4418_1_1594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_4418_1_121)) (Nat.mul (nat_lit 10000000000) ec24948_4418_1_559) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1404 g ec24948_4418_1_121 ec24948_4418_1_559 (nat_lit 10000000000) (ec24948_4418_1_1584 g)

theorem ec24948_4418_1_1595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec24948_4418_1_121) (Nat.mul (nat_lit 1048576) ec24948_4418_1_557) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1400 g ec24948_4418_1_121 ec24948_4418_1_557 (nat_lit 1048576) (ec24948_4418_1_1585 g)

theorem ec24948_4418_1_1601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec24948_4418_1_594 g) (ec24948_4418_1_550 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_754 ec24948_4418_1_738) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1406 g (ec24948_4418_1_550 g) (ec24948_4418_1_594 g) ec24948_4418_1_754 ec24948_4418_1_738 (ec24948_4418_1_1395 g ec24948_4418_1_437 (ec24948_4418_1_550 g) (ec24948_4418_1_1314 g) (ec24948_4418_1_1527 g)) (ec24948_4418_1_1396 g ec24948_4418_1_422 (ec24948_4418_1_594 g) (ec24948_4418_1_1276 g) (ec24948_4418_1_1529 g))

theorem ec24948_4418_1_1603 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_754 ec24948_4418_1_738) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1601 g (ec24948_4418_1_574 g)

theorem ec24948_4418_1_1606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_760 (ec24948_4418_1_1492 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_760 (ec24948_4418_1_326 g a) (ec24948_4418_1_1492 g T a) (ec24948_4418_1_1543 g T a)

theorem ec24948_4418_1_1608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1062) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_1062 Bool.false (nat_lit 65535) (ec24948_4418_1_1592 g)

theorem ec24948_4418_1_1609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add (nat_lit 0) ec24948_4418_1_557) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1402 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 (nat_lit 0) ec24948_4418_1_557 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_4418_1_1398 g)) (ec24948_4418_1_1585 g)

theorem ec24948_4418_1_1610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add (nat_lit 0) ec24948_4418_1_557) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1609 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec24948_4418_1_1612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) ec24948_4418_1_610 ec24948_4418_1_632 → @Eq.{1} Real ec24948_4418_1_610 ec24948_4418_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_575 ec24948_4418_1_632) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1406 g ec24948_4418_1_192 ec24948_4418_1_610 ec24948_4418_1_575 ec24948_4418_1_632 (ec24948_4418_1_1594 g)

theorem ec24948_4418_1_1616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1036) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_1036 Bool.false (nat_lit 65535) (ec24948_4418_1_1603 g)

theorem ec24948_4418_1_1622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_72 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_551) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_551 (ec24948_4418_1_72 g) (ec24948_4418_1_1450 g T a) (ec24948_4418_1_1570 g T a)

theorem ec24948_4418_1_1623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_72 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_551) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_551 (ec24948_4418_1_72 g) (ec24948_4418_1_1450 g T a) (ec24948_4418_1_1570 g T a)

theorem ec24948_4418_1_1624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_551 (ec24948_4418_1_1450 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_551 (ec24948_4418_1_72 g) (ec24948_4418_1_1450 g T a) (ec24948_4418_1_1570 g T a)

theorem ec24948_4418_1_1627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 65280409599998951422)) ec24948_4418_1_581) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_581 Bool.true (nat_lit 65280409599998951422) (ec24948_4418_1_1610 g)

theorem ec24948_4418_1_1628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1070 ec24948_4418_1_1115) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1070 ec24948_4418_1_1115 Bool.false Bool.false (ec24948_4418_1_1608 g)

theorem ec24948_4418_1_1631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1054 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1053 ec24948_4418_1_1054) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1053 ec24948_4418_1_1054 Bool.false Bool.false (ec24948_4418_1_1616 g)

theorem ec24948_4418_1_1638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_962 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_611 ec24948_4418_1_962) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_611 ec24948_4418_1_962 Bool.true Bool.false (ec24948_4418_1_1627 g)

theorem ec24948_4418_1_1643 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec24948_4418_1_550 g) (ec24948_4418_1_101 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_732 ec24948_4418_1_757) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1406 g (ec24948_4418_1_101 g) (ec24948_4418_1_550 g) ec24948_4418_1_732 ec24948_4418_1_757 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_4418_1_1398 g) (ec24948_4418_1_66 g) ec24948_4418_1_732 (ec24948_4418_1_1400 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_711 (nat_lit 390) (ec24948_4418_1_1535 g))) (ec24948_4418_1_1396 g ec24948_4418_1_437 (ec24948_4418_1_550 g) (ec24948_4418_1_1314 g) (ec24948_4418_1_1527 g))

theorem ec24948_4418_1_1644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_732 ec24948_4418_1_757) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1643 g (ec24948_4418_1_1018 g)

theorem ec24948_4418_1_1651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1037) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_1037 Bool.false (nat_lit 65535) (ec24948_4418_1_1644 g)

theorem ec24948_4418_1_1652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 261121638530664628236) ec24948_4418_1_537 (Nat.add (Nat.add ec24948_4418_1_1390 ec24948_4418_1_1441) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec24948_4418_1_576) (ec24948_4418_1_546 ec24948_4418_1_518))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (Nat.add ec24948_4418_1_1390 ec24948_4418_1_1441) s → @LE.le.{0} Real Real.instLE (ec24948_4418_1_786 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_672 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g) (Nat.add ec24948_4418_1_1390 ec24948_4418_1_1441) (ec24948_4418_1_786 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_672 g)) (ec24948_4418_1_546 ec24948_4418_1_518) (Nat.mul (nat_lit 2) ec24948_4418_1_576) (ec24948_4418_1_1396 g ec24948_4418_1_518 (ec24948_4418_1_786 g) (ec24948_4418_1_1380 g) (ec24948_4418_1_1399 g)) (ec24948_4418_1_1587 g)

theorem ec24948_4418_1_1653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 261121638530664628236) ec24948_4418_1_537 (Nat.add (Nat.add ec24948_4418_1_1390 ec24948_4418_1_1441) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec24948_4418_1_576) (ec24948_4418_1_546 ec24948_4418_1_518))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (Nat.add ec24948_4418_1_1390 ec24948_4418_1_1441) s → @LE.le.{0} Real Real.instLE (ec24948_4418_1_786 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_672 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1652 g (nat_lit 0)

theorem ec24948_4418_1_1654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (Nat.add ec24948_4418_1_1390 ec24948_4418_1_1441) s → @LE.le.{0} Real Real.instLE (ec24948_4418_1_786 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_672 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1653 g (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_4418_1_1655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261121638530664628236) ec24948_4418_1_537 (ec24948_4418_1_1392 g)) (Nat.add ec24948_4418_1_1390 ec24948_4418_1_1441) Bool.true → @LE.le.{0} Real Real.instLE (ec24948_4418_1_786 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_672 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1654 g Bool.true

theorem ec24948_4418_1_1657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_718 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_534) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_534 (ec24948_4418_1_718 g T) (ec24948_4418_1_1446 g T a) (ec24948_4418_1_1624 g T a)

theorem ec24948_4418_1_1658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_718 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_534) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_534 (ec24948_4418_1_718 g T) (ec24948_4418_1_1446 g T a) (ec24948_4418_1_1624 g T a)

theorem ec24948_4418_1_1659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_534 (ec24948_4418_1_1446 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_534 (ec24948_4418_1_718 g T) (ec24948_4418_1_1446 g T a) (ec24948_4418_1_1624 g T a)

theorem ec24948_4418_1_1660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_695 ec24948_4418_1_711) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1401 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) ec24948_4418_1_695 ec24948_4418_1_711 (ec24948_4418_1_1395 g ec24948_4418_1_353 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1246 g) (ec24948_4418_1_1536 g)) (ec24948_4418_1_1535 g)

theorem ec24948_4418_1_1661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_695 ec24948_4418_1_711) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1660 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_size g)

theorem ec24948_4418_1_1666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 6528040959)) ec24948_4418_1_1004) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_1004 Bool.false (nat_lit 6528040959) (ec24948_4418_1_1661 g)

theorem ec24948_4418_1_1674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_739 (ec24948_4418_1_1488 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_739 (ec24948_4418_1_594 g) (ec24948_4418_1_1488 g T a) (ec24948_4418_1_1606 g T a)

theorem ec24948_4418_1_1677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_942 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1024 ec24948_4418_1_942) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1024 ec24948_4418_1_942 Bool.false Bool.false (ec24948_4418_1_1666 g)

theorem ec24948_4418_1_1684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_517 (ec24948_4418_1_1440 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_517 (ec24948_4418_1_787 g T) (ec24948_4418_1_1440 g T a) (ec24948_4418_1_1659 g T a)

theorem ec24948_4418_1_1685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_787 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_517) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_517 (ec24948_4418_1_787 g T) (ec24948_4418_1_1440 g T a) (ec24948_4418_1_1659 g T a)

theorem ec24948_4418_1_1686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_787 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_517) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_517 (ec24948_4418_1_787 g T) (ec24948_4418_1_1440 g T a) (ec24948_4418_1_1659 g T a)

theorem ec24948_4418_1_1690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_641 ec24948_4418_1_690) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1548 g (ec24948_4418_1_1396 g ec24948_4418_1_353 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1246 g) (ec24948_4418_1_1536 g))

theorem ec24948_4418_1_1691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_641 ec24948_4418_1_690) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1690 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.KR_order g)

theorem ec24948_4418_1_1694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 6528040959)) ec24948_4418_1_982) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_982 Bool.false (nat_lit 6528040959) (ec24948_4418_1_1691 g)

theorem ec24948_4418_1_1703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec24948_4418_1_692 g) (ec24948_4418_1_645 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1063 ec24948_4418_1_675) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1557 g (ec24948_4418_1_1396 g ec24948_4418_1_297 (ec24948_4418_1_692 g) (ec24948_4418_1_1119 g) (ec24948_4418_1_1537 g))

theorem ec24948_4418_1_1705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1063 ec24948_4418_1_675) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1703 g (ec24948_4418_1_1268 g)

theorem ec24948_4418_1_1708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_692 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_721) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_721 (ec24948_4418_1_692 g) (ec24948_4418_1_1485 g T a) (ec24948_4418_1_1674 g T a)

theorem ec24948_4418_1_1710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_721 (ec24948_4418_1_1485 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_721 (ec24948_4418_1_692 g) (ec24948_4418_1_1485 g T a) (ec24948_4418_1_1674 g T a)

theorem ec24948_4418_1_1711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_723 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_508) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_508 (ec24948_4418_1_723 g) (ec24948_4418_1_1433 g T a) (ec24948_4418_1_1684 g T a)

theorem ec24948_4418_1_1712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_508 (ec24948_4418_1_1433 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_508 (ec24948_4418_1_723 g) (ec24948_4418_1_1433 g T a) (ec24948_4418_1_1684 g T a)

theorem ec24948_4418_1_1713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_723 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_508) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_508 (ec24948_4418_1_723 g) (ec24948_4418_1_1433 g T a) (ec24948_4418_1_1684 g T a)

theorem ec24948_4418_1_1715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 65535)) ec24948_4418_1_1183) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_1183 Bool.false (nat_lit 65535) (ec24948_4418_1_1705 g)

theorem ec24948_4418_1_1719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_606 ec24948_4418_1_646) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1574 g (ec24948_4418_1_1396 g ec24948_4418_1_223 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1096 g) (ec24948_4418_1_1539 g))

theorem ec24948_4418_1_1720 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_606 ec24948_4418_1_646) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1719 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g)

theorem ec24948_4418_1_1722 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 6528040959)) ec24948_4418_1_957) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_957 Bool.false (nat_lit 6528040959) (ec24948_4418_1_1720 g)

theorem ec24948_4418_1_1723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_624 ec24948_4418_1_599) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1561 g (ec24948_4418_1_1559 g)

theorem ec24948_4418_1_1724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_624 ec24948_4418_1_599) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1723 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec24948_4418_1_1729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_747 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_481) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_481 (ec24948_4418_1_747 g) (ec24948_4418_1_1410 g T a) (ec24948_4418_1_1712 g T a)

theorem ec24948_4418_1_1730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_481 (ec24948_4418_1_1410 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_481 (ec24948_4418_1_747 g) (ec24948_4418_1_1410 g T a) (ec24948_4418_1_1712 g T a)

theorem ec24948_4418_1_1731 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_747 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_481) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_481 (ec24948_4418_1_747 g) (ec24948_4418_1_1410 g T a) (ec24948_4418_1_1712 g T a)

theorem ec24948_4418_1_1732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 6528040959)) ec24948_4418_1_933) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_933 Bool.false (nat_lit 6528040959) (ec24948_4418_1_1724 g)

theorem ec24948_4418_1_1733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_993 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_967 ec24948_4418_1_993) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_967 ec24948_4418_1_993 Bool.false Bool.false (ec24948_4418_1_1722 g)

theorem ec24948_4418_1_1734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) ec24948_4418_1_486 ec24948_4418_1_859 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_692 g) ec24948_4418_1_486) (Nat.add ec24948_4418_1_1057 ec24948_4418_1_859) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (ec24948_4418_1_692 g) ec24948_4418_1_486 ec24948_4418_1_1057 ec24948_4418_1_859 (ec24948_4418_1_1708 g T a)

theorem ec24948_4418_1_1739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec24948_4418_1_610 ec24948_4418_1_192 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_575 ec24948_4418_1_632) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1612 g (ec24948_4418_1_1552 g)

theorem ec24948_4418_1_1740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_575 ec24948_4418_1_632) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1739 g ec24948_4418_1_956

theorem ec24948_4418_1_1741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_700 (ec24948_4418_1_1484 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_700 (ec24948_4418_1_67 g) (ec24948_4418_1_1484 g T a) (ec24948_4418_1_1710 g T a)

theorem ec24948_4418_1_1743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_67 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_700) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_700 (ec24948_4418_1_67 g) (ec24948_4418_1_1484 g T a) (ec24948_4418_1_1710 g T a)

theorem ec24948_4418_1_1749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_672 g) ec24948_4418_1_121) (Nat.add ec24948_4418_1_588 ec24948_4418_1_557) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1588 g (ec24948_4418_1_1585 g)

theorem ec24948_4418_1_1751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_1245 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_472) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_472 (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1373 g T a) (ec24948_4418_1_1730 g T a)

theorem ec24948_4418_1_1752 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_1245 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_472) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_472 (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1373 g T a) (ec24948_4418_1_1730 g T a)

theorem ec24948_4418_1_1753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_472 (ec24948_4418_1_1373 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_472 (ec24948_4418_1_1245 g T a) (ec24948_4418_1_1373 g T a) (ec24948_4418_1_1730 g T a)

theorem ec24948_4418_1_1754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.mul (Nat.succ (nat_lit 6528040959)) ec24948_4418_1_915) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1403 g ec24948_4418_1_915 Bool.false (nat_lit 6528040959) (ec24948_4418_1_1740 g)

theorem ec24948_4418_1_1758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1398 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_672 g) ec24948_4418_1_178) (Nat.add ec24948_4418_1_588 ec24948_4418_1_578) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1589 g (ec24948_4418_1_1595 g)

theorem ec24948_4418_1_1765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_449 (ec24948_4418_1_1345 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_449 (ec24948_4418_1_773 g T) (ec24948_4418_1_1345 g T a) (ec24948_4418_1_1753 g T a)

theorem ec24948_4418_1_1766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_773 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_449) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_449 (ec24948_4418_1_773 g T) (ec24948_4418_1_1345 g T a) (ec24948_4418_1_1753 g T a)

theorem ec24948_4418_1_1772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec24948_4418_1_786 g) (ec24948_4418_1_752 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_812 ec24948_4418_1_886) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_4418_1_1398 g) (ec24948_4418_1_786 g) (ec24948_4418_1_752 g) ec24948_4418_1_812 ec24948_4418_1_886 (ec24948_4418_1_1395 g ec24948_4418_1_518 (ec24948_4418_1_786 g) (ec24948_4418_1_1380 g) (ec24948_4418_1_1399 g)) (ec24948_4418_1_1749 g)

theorem ec24948_4418_1_1773 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_812 ec24948_4418_1_886) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1772 g (ec24948_4418_1_749 g)

theorem ec24948_4418_1_1775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_978 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_682) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_682 (ec24948_4418_1_978 g a) (ec24948_4418_1_1467 g T a) (ec24948_4418_1_1741 g T a)

theorem ec24948_4418_1_1776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_682 (ec24948_4418_1_1467 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_682 (ec24948_4418_1_978 g a) (ec24948_4418_1_1467 g T a) (ec24948_4418_1_1741 g T a)

theorem ec24948_4418_1_1777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_978 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_682) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_682 (ec24948_4418_1_978 g a) (ec24948_4418_1_1467 g T a) (ec24948_4418_1_1741 g T a)

theorem ec24948_4418_1_1784 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_425) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_425 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1339 g T a) (ec24948_4418_1_1765 g T a)

theorem ec24948_4418_1_1785 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_425) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_425 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1339 g T a) (ec24948_4418_1_1765 g T a)

theorem ec24948_4418_1_1786 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_425 (ec24948_4418_1_1339 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_425 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1339 g T a) (ec24948_4418_1_1765 g T a)

theorem ec24948_4418_1_1793 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_978 g a))) (Nat.mul (nat_lit 65536) ec24948_4418_1_1040) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1506 g T a (ec24948_4418_1_978 g a) ec24948_4418_1_1040 (nat_lit 65536) (ec24948_4418_1_1775 g T a)

theorem ec24948_4418_1_1794 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_67 g) ec24948_4418_1_1050 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_978 g a) (ec24948_4418_1_67 g)) (Nat.add ec24948_4418_1_1039 ec24948_4418_1_1050) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (ec24948_4418_1_978 g a) (ec24948_4418_1_67 g) ec24948_4418_1_1039 ec24948_4418_1_1050 (ec24948_4418_1_1777 g T a)

theorem ec24948_4418_1_1795 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_401 (ec24948_4418_1_1198 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_401 (ec24948_4418_1_1247 g T a) (ec24948_4418_1_1198 g) (ec24948_4418_1_1786 g T a)

theorem ec24948_4418_1_1796 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_1247 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_401) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_401 (ec24948_4418_1_1247 g T a) (ec24948_4418_1_1198 g) (ec24948_4418_1_1786 g T a)

theorem ec24948_4418_1_1797 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_1247 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_401) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_401 (ec24948_4418_1_1247 g T a) (ec24948_4418_1_1198 g) (ec24948_4418_1_1786 g T a)

theorem ec24948_4418_1_1804 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1053 ec24948_4418_1_1054) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1631 g (ec24948_4418_1_1651 g)

theorem ec24948_4418_1_1805 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_648 (ec24948_4418_1_1460 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_648 (ec24948_4418_1_971 g a) (ec24948_4418_1_1460 g T a) (ec24948_4418_1_1776 g T a)

theorem ec24948_4418_1_1807 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_971 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_648) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_648 (ec24948_4418_1_971 g a) (ec24948_4418_1_1460 g T a) (ec24948_4418_1_1776 g T a)

theorem ec24948_4418_1_1809 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1094 ec24948_4418_1_1194) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1545 g (ec24948_4418_1_1715 g)

theorem ec24948_4418_1_1815 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_370 (ec24948_4418_1_1156 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_370 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1156 g) (ec24948_4418_1_1795 g T a)

theorem ec24948_4418_1_1816 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_370) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_370 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1156 g) (ec24948_4418_1_1795 g T a)

theorem ec24948_4418_1_1817 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_370) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_370 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1156 g) (ec24948_4418_1_1795 g T a)

theorem ec24948_4418_1_1820 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1306 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1262 ec24948_4418_1_1306) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1262 ec24948_4418_1_1306 Bool.false Bool.false (ec24948_4418_1_1804 g)

theorem ec24948_4418_1_1827 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_971 g a) ec24948_4418_1_178) ec24948_4418_1_1202 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_978 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_971 g a) ec24948_4418_1_178) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1049 ec24948_4418_1_1202) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1509 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_978 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_971 g a) ec24948_4418_1_178) ec24948_4418_1_1049 ec24948_4418_1_1202 (ec24948_4418_1_1793 g T a)

theorem ec24948_4418_1_1832 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_272 (ec24948_4418_1_1107 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_272 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1107 g) (ec24948_4418_1_1815 g T a)

theorem ec24948_4418_1_1833 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_272) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_272 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1107 g) (ec24948_4418_1_1815 g T a)

theorem ec24948_4418_1_1834 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_272) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_272 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1107 g) (ec24948_4418_1_1815 g T a)

theorem ec24948_4418_1_1835 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) ec24948_4418_1_178 ec24948_4418_1_850 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_971 g a) ec24948_4418_1_178) (Nat.add ec24948_4418_1_1031 ec24948_4418_1_850) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (ec24948_4418_1_971 g a) ec24948_4418_1_178 ec24948_4418_1_1031 ec24948_4418_1_850 (ec24948_4418_1_1807 g T a)

theorem ec24948_4418_1_1844 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_1014 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_621) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_621 (ec24948_4418_1_1014 g a) (ec24948_4418_1_1456 g T a) (ec24948_4418_1_1805 g T a)

theorem ec24948_4418_1_1845 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_1014 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_621) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_621 (ec24948_4418_1_1014 g a) (ec24948_4418_1_1456 g T a) (ec24948_4418_1_1805 g T a)

theorem ec24948_4418_1_1846 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_621 (ec24948_4418_1_1456 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_621 (ec24948_4418_1_1014 g a) (ec24948_4418_1_1456 g T a) (ec24948_4418_1_1805 g T a)

theorem ec24948_4418_1_1850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_610) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_224) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_224 ec24948_4418_1_610 (ec24948_4418_1_924 g) (ec24948_4418_1_1832 g T a)

theorem ec24948_4418_1_1851 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) ec24948_4418_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_224) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_224 ec24948_4418_1_610 (ec24948_4418_1_924 g) (ec24948_4418_1_1832 g T a)

theorem ec24948_4418_1_1852 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_224 (ec24948_4418_1_924 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_224 ec24948_4418_1_610 (ec24948_4418_1_924 g) (ec24948_4418_1_1832 g T a)

theorem ec24948_4418_1_1855 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_692 g)) (ec24948_4418_1_685 g ec24948_4418_1_178) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_696 ec24948_4418_1_894) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1555 g (ec24948_4418_1_1758 g)

theorem ec24948_4418_1_1857 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_142) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_869 g) (ec24948_4418_1_1852 g T a)

theorem ec24948_4418_1_1858 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_142) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_869 g) (ec24948_4418_1_1852 g T a)

theorem ec24948_4418_1_1859 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_142 (ec24948_4418_1_869 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_142 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_869 g) (ec24948_4418_1_1852 g T a)

theorem ec24948_4418_1_1861 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_696 ec24948_4418_1_894) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1855 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec24948_4418_1_672 g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_4418_1_672 g) (ec24948_4418_1_1227 g)))

theorem ec24948_4418_1_1863 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_116 T) ec24948_4418_1_984 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1014 g a) (ec24948_4418_1_116 T)) (Nat.add ec24948_4418_1_1026 ec24948_4418_1_984) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (ec24948_4418_1_1014 g a) (ec24948_4418_1_116 T) ec24948_4418_1_1026 ec24948_4418_1_984 (ec24948_4418_1_1844 g T a)

theorem ec24948_4418_1_1866 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_978 g a) (ec24948_4418_1_67 g)) ec24948_4418_1_1260 → @LE.le.{0} Real Real.instLE (ec24948_4418_1_1014 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_978 g a) (ec24948_4418_1_67 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1025 ec24948_4418_1_1260) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a (ec24948_4418_1_1014 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_978 g a) (ec24948_4418_1_67 g)) ec24948_4418_1_1025 ec24948_4418_1_1260 (ec24948_4418_1_1845 g T a)

theorem ec24948_4418_1_1867 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1101 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1095 ec24948_4418_1_1101) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1095 ec24948_4418_1_1101 Bool.true Bool.true (ec24948_4418_1_1861 g)

theorem ec24948_4418_1_1868 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_600 (ec24948_4418_1_1455 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_600 (ec24948_4418_1_553 g) (ec24948_4418_1_1455 g T a) (ec24948_4418_1_1846 g T a)

theorem ec24948_4418_1_1872 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_553 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_79) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_79 (ec24948_4418_1_553 g) ec24948_4418_1_490 (ec24948_4418_1_1859 g T a)

theorem ec24948_4418_1_1873 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (ec24948_4418_1_553 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_79) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_79 (ec24948_4418_1_553 g) ec24948_4418_1_490 (ec24948_4418_1_1859 g T a)

theorem ec24948_4418_1_1874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_79 ec24948_4418_1_490 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_79 (ec24948_4418_1_553 g) ec24948_4418_1_490 (ec24948_4418_1_1859 g T a)

theorem ec24948_4418_1_1896 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_611 ec24948_4418_1_962) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1638 g (ec24948_4418_1_1732 g)

theorem ec24948_4418_1_1911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 ec24948_4418_1_14) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a ec24948_4418_1_14 ec24948_4418_1_164 ec24948_4418_1_303 (ec24948_4418_1_1874 g T a)

theorem ec24948_4418_1_1912 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a) ec24948_4418_1_14 ec24948_4418_1_303 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1471 g T a ec24948_4418_1_14 ec24948_4418_1_164 ec24948_4418_1_303 (ec24948_4418_1_1874 g T a)

theorem ec24948_4418_1_1913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) ec24948_4418_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 ec24948_4418_1_14) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a ec24948_4418_1_14 ec24948_4418_1_164 ec24948_4418_1_303 (ec24948_4418_1_1874 g T a)

theorem ec24948_4418_1_1918 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) ec24948_4418_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_671 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1469 g T a (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 261357568130760048668)) (ec24948_4418_1_1912 g T a)

theorem ec24948_4418_1_1919 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 261357568130760048668) ec24948_4418_1_671 (ec24948_4418_1_1466 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_4418_1_121) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_671 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1468 g T a (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 261357568130760048668)) (ec24948_4418_1_1912 g T a)

theorem ec24948_4418_1_1920 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_806 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_582) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_582 (ec24948_4418_1_806 g) (ec24948_4418_1_1449 g T a) (ec24948_4418_1_1868 g T a)

theorem ec24948_4418_1_1921 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_806 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_582) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_582 (ec24948_4418_1_806 g) (ec24948_4418_1_1449 g T a) (ec24948_4418_1_1868 g T a)

theorem ec24948_4418_1_1922 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_582 (ec24948_4418_1_1449 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_582 (ec24948_4418_1_806 g) (ec24948_4418_1_1449 g T a) (ec24948_4418_1_1868 g T a)

theorem ec24948_4418_1_1929 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1070 ec24948_4418_1_1115) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1628 g (ec24948_4418_1_1773 g)

theorem ec24948_4418_1_1931 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_967 ec24948_4418_1_993) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1733 g (ec24948_4418_1_1694 g)

theorem ec24948_4418_1_1932 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1024 ec24948_4418_1_942) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1677 g (ec24948_4418_1_1754 g)

theorem ec24948_4418_1_1933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_692 g) ec24948_4418_1_486) ec24948_4418_1_1213 → @LE.le.{0} Real Real.instLE (ec24948_4418_1_806 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_692 g) ec24948_4418_1_486) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1012 ec24948_4418_1_1213) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a (ec24948_4418_1_806 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_692 g) ec24948_4418_1_486) ec24948_4418_1_1012 ec24948_4418_1_1213 (ec24948_4418_1_1921 g T a)

theorem ec24948_4418_1_1937 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1215 ec24948_4418_1_1222) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1215 ec24948_4418_1_1222 Bool.false Bool.false (ec24948_4418_1_1931 g)

theorem ec24948_4418_1_1940 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_1056 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_560) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_560 (ec24948_4418_1_1056 g T a) (ec24948_4418_1_1442 g T a) (ec24948_4418_1_1922 g T a)

theorem ec24948_4418_1_1941 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_560 (ec24948_4418_1_1442 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_560 (ec24948_4418_1_1056 g T a) (ec24948_4418_1_1442 g T a) (ec24948_4418_1_1922 g T a)

theorem ec24948_4418_1_1942 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_1056 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_560) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_560 (ec24948_4418_1_1056 g T a) (ec24948_4418_1_1442 g T a) (ec24948_4418_1_1922 g T a)

theorem ec24948_4418_1_1951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_806 g) ec24948_4418_1_1009 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1056 g T a) (ec24948_4418_1_806 g)) (Nat.add ec24948_4418_1_997 ec24948_4418_1_1009) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (ec24948_4418_1_1056 g T a) (ec24948_4418_1_806 g) ec24948_4418_1_997 ec24948_4418_1_1009 (ec24948_4418_1_1940 g T a)

theorem ec24948_4418_1_1952 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1014 g a) (ec24948_4418_1_116 T)) ec24948_4418_1_1242 → @LE.le.{0} Real Real.instLE (ec24948_4418_1_1056 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1014 g a) (ec24948_4418_1_116 T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_998 ec24948_4418_1_1242) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a (ec24948_4418_1_1056 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1014 g a) (ec24948_4418_1_116 T)) ec24948_4418_1_998 ec24948_4418_1_1242 (ec24948_4418_1_1942 g T a)

theorem ec24948_4418_1_1955 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_535 (ec24948_4418_1_1408 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_535 (ec24948_4418_1_1212 g T a) (ec24948_4418_1_1408 g T a) (ec24948_4418_1_1941 g T a)

theorem ec24948_4418_1_1956 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_1212 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_535) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_535 (ec24948_4418_1_1212 g T a) (ec24948_4418_1_1408 g T a) (ec24948_4418_1_1941 g T a)

theorem ec24948_4418_1_1958 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_1212 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_535) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_535 (ec24948_4418_1_1212 g T a) (ec24948_4418_1_1408 g T a) (ec24948_4418_1_1941 g T a)

theorem ec24948_4418_1_1961 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) ec24948_4418_1_486 ec24948_4418_1_859 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1212 g T a) ec24948_4418_1_486) (Nat.add ec24948_4418_1_988 ec24948_4418_1_859) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1511 g T a (ec24948_4418_1_1212 g T a) ec24948_4418_1_486 ec24948_4418_1_988 ec24948_4418_1_859 (ec24948_4418_1_1958 g T a)

theorem ec24948_4418_1_1963 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1056 g T a) (ec24948_4418_1_806 g)) ec24948_4418_1_1241 → @LE.le.{0} Real Real.instLE (ec24948_4418_1_1212 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1056 g T a) (ec24948_4418_1_806 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_987 ec24948_4418_1_1241) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a (ec24948_4418_1_1212 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1056 g T a) (ec24948_4418_1_806 g)) ec24948_4418_1_987 ec24948_4418_1_1241 (ec24948_4418_1_1956 g T a)

theorem ec24948_4418_1_1965 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_525 (ec24948_4418_1_1393 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_525 (ec24948_4418_1_116 T) (ec24948_4418_1_1393 g T a) (ec24948_4418_1_1955 g T a)

theorem ec24948_4418_1_1966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_116 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_525) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_525 (ec24948_4418_1_116 T) (ec24948_4418_1_1393 g T a) (ec24948_4418_1_1955 g T a)

theorem ec24948_4418_1_1973 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_510 (ec24948_4418_1_1387 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_510 (ec24948_4418_1_596 g) (ec24948_4418_1_1387 g T a) (ec24948_4418_1_1965 g T a)

theorem ec24948_4418_1_1981 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1081 ec24948_4418_1_1284) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1562 g (ec24948_4418_1_1929 g)

theorem ec24948_4418_1_1985 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_488 (ec24948_4418_1_1383 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_488 (ec24948_4418_1_72 g) (ec24948_4418_1_1383 g T a) (ec24948_4418_1_1973 g T a)

theorem ec24948_4418_1_1990 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_978 g a) (ec24948_4418_1_67 g)) (Nat.add ec24948_4418_1_1039 ec24948_4418_1_1050) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1794 g T a (ec24948_4418_1_1743 g T a)

theorem ec24948_4418_1_1991 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1375 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1336 ec24948_4418_1_1375) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1336 ec24948_4418_1_1375 Bool.false Bool.false (ec24948_4418_1_1981 g)

theorem ec24948_4418_1_1996 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_471 (ec24948_4418_1_1361 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_471 (ec24948_4418_1_718 g T) (ec24948_4418_1_1361 g T a) (ec24948_4418_1_1985 g T a)

theorem ec24948_4418_1_2002 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_787 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_436) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_436 (ec24948_4418_1_787 g T) (ec24948_4418_1_1340 g T a) (ec24948_4418_1_1996 g T a)

theorem ec24948_4418_1_2003 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_436 (ec24948_4418_1_1340 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_436 (ec24948_4418_1_787 g T) (ec24948_4418_1_1340 g T a) (ec24948_4418_1_1996 g T a)

theorem ec24948_4418_1_2012 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_4418_1_1247 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_4418_1_800 ec24948_4418_1_431) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1501 g T a ec24948_4418_1_431 (ec24948_4418_1_1247 g T a) (ec24948_4418_1_1203 g a) (ec24948_4418_1_2003 g T a)

theorem ec24948_4418_1_2013 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_431 (ec24948_4418_1_1203 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_431 (ec24948_4418_1_1247 g T a) (ec24948_4418_1_1203 g a) (ec24948_4418_1_2003 g T a)

theorem ec24948_4418_1_2014 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) (ec24948_4418_1_1247 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_431) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_431 (ec24948_4418_1_1247 g T a) (ec24948_4418_1_1203 g a) (ec24948_4418_1_2003 g T a)

theorem ec24948_4418_1_2015 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (ec24948_4418_1_1247 g T a) ec24948_4418_1_930 → @LT.lt.{0} Real Real.instLT (ec24948_4418_1_787 g T) (ec24948_4418_1_1247 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_958 ec24948_4418_1_930) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1509 g T a (ec24948_4418_1_787 g T) (ec24948_4418_1_1247 g T a) ec24948_4418_1_958 ec24948_4418_1_930 (ec24948_4418_1_2002 g T a)

theorem ec24948_4418_1_2021 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1262 ec24948_4418_1_1306) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1820 g (ec24948_4418_1_1809 g)

theorem ec24948_4418_1_2024 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_394 (ec24948_4418_1_1167 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_394 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.size g) (ec24948_4418_1_1167 g a) (ec24948_4418_1_2013 g T a)

theorem ec24948_4418_1_2027 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1212 g T a) ec24948_4418_1_486) ec24948_4418_1_1192 → @LE.le.{0} Real Real.instLE (ec24948_4418_1_1247 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1212 g T a) ec24948_4418_1_486) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_937 ec24948_4418_1_1192) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1507 g T a (ec24948_4418_1_1247 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1212 g T a) ec24948_4418_1_486) ec24948_4418_1_937 ec24948_4418_1_1192 (ec24948_4418_1_2012 g T a)

theorem ec24948_4418_1_2036 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_355 (ec24948_4418_1_1108 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_355 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec24948_4418_1_1108 g a) (ec24948_4418_1_2024 g T a)

theorem ec24948_4418_1_2040 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_285 (ec24948_4418_1_1073 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_285 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_1073 g a) (ec24948_4418_1_2036 g T a)

theorem ec24948_4418_1_2049 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_198 (ec24948_4418_1_831 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_198 ec24948_4418_1_610 (ec24948_4418_1_831 g a) (ec24948_4418_1_2040 g T a)

theorem ec24948_4418_1_2060 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_140 (ec24948_4418_1_741 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_140 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec24948_4418_1_741 g a) (ec24948_4418_1_2049 g T a)

theorem ec24948_4418_1_2071 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_100 ec24948_4418_1_633 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_100 (ec24948_4418_1_20 g a) ec24948_4418_1_633 (ec24948_4418_1_2060 g T a)

theorem ec24948_4418_1_2077 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1095 ec24948_4418_1_1101) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1867 g (ec24948_4418_1_1896 g)

theorem ec24948_4418_1_2079 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) ec24948_4418_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 ec24948_4418_1_17) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a ec24948_4418_1_17 ec24948_4418_1_467 ec24948_4418_1_305 (ec24948_4418_1_2071 g T a)

theorem ec24948_4418_1_2080 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a) ec24948_4418_1_17 ec24948_4418_1_305 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1503 g T a ec24948_4418_1_17 ec24948_4418_1_467 ec24948_4418_1_305 (ec24948_4418_1_2071 g T a)

theorem ec24948_4418_1_2084 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1335 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1282 ec24948_4418_1_1335) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1282 ec24948_4418_1_1335 Bool.true Bool.false (ec24948_4418_1_2077 g)

theorem ec24948_4418_1_2085 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 202661880325395441691027046400) ec24948_4418_1_800 (ec24948_4418_1_1497 g T a)) ec24948_4418_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_4418_1_800 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1499 g T a (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 202661880325395441691027046400)) (ec24948_4418_1_2080 g T a)

theorem ec24948_4418_1_2087 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec24948_4418_1_467) (Nat.mul (nat_lit 1) ec24948_4418_1_839) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1510 g T a ec24948_4418_1_467 ec24948_4418_1_839 (nat_lit 1) (ec24948_4418_1_2079 g T a)

theorem ec24948_4418_1_2093 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec24948_4418_1_121) (Nat.mul (nat_lit 1048576) ec24948_4418_1_828) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1515 g T a (nat_lit 1048576) (ec24948_4418_1_2085 g T a)

theorem ec24948_4418_1_2102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1014 g a) (ec24948_4418_1_116 T)) (Nat.add ec24948_4418_1_1026 ec24948_4418_1_984) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1863 g T a (ec24948_4418_1_1966 g T a)

theorem ec24948_4418_1_2104 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1215 ec24948_4418_1_1222) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1937 g (ec24948_4418_1_1932 g)

theorem ec24948_4418_1_2105 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1056 g T a) (ec24948_4418_1_806 g)) (Nat.add ec24948_4418_1_997 ec24948_4418_1_1009) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1951 g T a (ec24948_4418_1_1920 g T a)

theorem ec24948_4418_1_2109 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_4418_1_1014 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_978 g a) (ec24948_4418_1_67 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1025 ec24948_4418_1_1260) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1866 g T a (ec24948_4418_1_1990 g T a)

theorem ec24948_4418_1_2112 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1025 ec24948_4418_1_1260) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2109 g T a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec24948_4418_1_971 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40000000004) ec24948_4418_1_106 (ec24948_4418_1_432 g) (Nat.add ec24948_4418_1_442 ec24948_4418_1_320) ec24948_4418_1_121 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_139 ec24948_4418_1_216 (ec24948_4418_1_1051 g) (ec24948_4418_1_505 g ec24948_4418_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_275 (ec24948_4418_1_502 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_4418_1_500 g) ec24948_4418_1_442 ec24948_4418_1_320 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_4418_1_500 g) ec24948_4418_1_192 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_193 ec24948_4418_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_4418_1_500 g) ec24948_4418_1_121 ec24948_4418_1_151 (nat_lit 10000000000) (ec24948_4418_1_505 g (nat_lit 1) ec24948_4418_1_121 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (ec24948_4418_1_890 g))) (ec24948_4418_1_499 g ec24948_4418_1_0 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_4418_1_275 (ec24948_4418_1_502 g)) (ec24948_4418_1_236 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec24948_4418_1_236 ec24948_4418_1_610 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec24948_4418_1_610 ec24948_4418_1_192 ec24948_4418_1_956) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_4418_1_500 g) ec24948_4418_1_227 Bool.true (nat_lit 9999999998) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_4418_1_500 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_4418_1_121 (nat_lit 0) ec24948_4418_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_4418_1_500 g)) (ec24948_4418_1_1051 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))

theorem ec24948_4418_1_2114 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1321) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1321 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2112 g T a)

theorem ec24948_4418_1_2118 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1322 ec24948_4418_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1322 ec24948_4418_1_1313 Bool.false Bool.false (ec24948_4418_1_2114 g T a)

theorem ec24948_4418_1_2121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_692 g) ec24948_4418_1_486) (Nat.add ec24948_4418_1_1057 ec24948_4418_1_859) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1734 g T a (ec24948_4418_1_2087 g T a)

theorem ec24948_4418_1_2136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_971 g a) ec24948_4418_1_178) (Nat.add ec24948_4418_1_1031 ec24948_4418_1_850) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1835 g T a (ec24948_4418_1_2093 g T a)

theorem ec24948_4418_1_2138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1336 ec24948_4418_1_1375) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1991 g (ec24948_4418_1_2021 g)

theorem ec24948_4418_1_2139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec24948_4418_1_787 g T) (ec24948_4418_1_1247 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_958 ec24948_4418_1_930) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2015 g T a (ec24948_4418_1_2014 g T a)

theorem ec24948_4418_1_2141 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_4418_1_1500 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1212 g T a) ec24948_4418_1_486) (Nat.add ec24948_4418_1_988 ec24948_4418_1_859) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1961 g T a (ec24948_4418_1_2087 g T a)

theorem ec24948_4418_1_2144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_4418_1_1056 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1014 g a) (ec24948_4418_1_116 T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_998 ec24948_4418_1_1242) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1952 g T a (ec24948_4418_1_2102 g T a)

theorem ec24948_4418_1_2145 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_998 ec24948_4418_1_1242) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2144 g T a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec24948_4418_1_1000 g a) (ec24948_4418_1_60 T)).1 (ec24948_4418_1_837 T hT))

theorem ec24948_4418_1_2150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1310) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1310 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2145 g T hT a)

theorem ec24948_4418_1_2152 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_4418_1_1212 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1056 g T a) (ec24948_4418_1_806 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_987 ec24948_4418_1_1241) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1963 g T a (ec24948_4418_1_2105 g T a)

theorem ec24948_4418_1_2158 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_987 ec24948_4418_1_1241) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2152 g T a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules Bool.false (ec24948_4418_1_1048 g T a) (ec24948_4418_1_786 g)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken ec24948_4418_1_121 (ec24948_4418_1_786 g) (ec24948_4418_1_1126 g (ec24948_4418_1_375 ec24948_4418_1_598) ec24948_4418_1_121 (ec24948_4418_1_786 g) ec24948_4418_1_221 ec24948_4418_1_332 (ec24948_4418_1_1415 g) (ec24948_4418_1_1344 g) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_4418_1_1174 g ec24948_4418_1_598 Bool.true Bool.false (ec24948_4418_1_1453 g) (ec24948_4418_1_1516 g)))))

theorem ec24948_4418_1_2161 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.mul (Nat.succ (nat_lit 56294995342131199)) ec24948_4418_1_1308) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1505 g T a ec24948_4418_1_1308 Bool.false (nat_lit 56294995342131199) (ec24948_4418_1_2158 g T a)

theorem ec24948_4418_1_2165 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_4418_1_806 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_692 g) ec24948_4418_1_486) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1012 ec24948_4418_1_1213) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1933 g T a (ec24948_4418_1_2121 g T a)

theorem ec24948_4418_1_2166 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) ec24948_4418_1_1281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1311 ec24948_4418_1_1281) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1508 g T a ec24948_4418_1_1311 ec24948_4418_1_1281 Bool.false Bool.false (ec24948_4418_1_2161 g T a)

theorem ec24948_4418_1_2167 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec24948_4418_1_978 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_971 g a) ec24948_4418_1_178) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1049 ec24948_4418_1_1202) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_1827 g T a (ec24948_4418_1_2136 g T a)

theorem ec24948_4418_1_2189 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1282 ec24948_4418_1_1335) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_2084 g (ec24948_4418_1_2104 g)

theorem ec24948_4418_1_2193 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) ec24948_4418_1_1441 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1390 ec24948_4418_1_1441) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1405 g ec24948_4418_1_1390 ec24948_4418_1_1441 Bool.true Bool.false (ec24948_4418_1_2189 g)

theorem ec24948_4418_1_2204 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec24948_4418_1_1247 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_4418_1_1212 g T a) ec24948_4418_1_486) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_937 ec24948_4418_1_1192) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec24948_4418_1_2027 g T a (ec24948_4418_1_2141 g T a)

theorem ec24948_4418_1_2209 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1500 g T a) (Nat.add ec24948_4418_1_1322 ec24948_4418_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec24948_4418_1_2118 g T a (ec24948_4418_1_2150 g T hT a)

theorem ec24948_4418_1_2216 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_4418_1_1398 g) (Nat.add ec24948_4418_1_1390 ec24948_4418_1_1441) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_2193 g (ec24948_4418_1_2138 g)

theorem ec24948_4418_1_2220 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec24948_4418_1_786 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_4418_1_672 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_4418_1_1655 g (ec24948_4418_1_2216 g)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


