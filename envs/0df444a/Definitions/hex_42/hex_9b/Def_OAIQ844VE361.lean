-- Prove2me | Definitions.hex_42.hex_9b.Def_OAIQ844VE361
-- name    : OAIQ844VE361
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:06:15.362895+00:00
-- url     : https://prove2.me/theorems/429ba5c9-526e-56bc-9cf0-72d578a97b0f
-- title:
--   Definitions bundle OAIQ844VE361 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 78 declarations of OpenAI's Lean: 4 definitions and 74 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_287`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_295`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_300`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5651_1_371`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE345`, `OAIQ844VE346`, `OAIQ844VE347`, `OAIQ844VE348`, `OAIQ844VE349` and `OAIQ844VE350` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE369`, `OAIQ844VE370` and `OAIQ844VE372`.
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
import Definitions.hex_8c.hex_01.Def_OAIQ844VE345
import Definitions.hex_ef.hex_ea.Def_OAIQ844VE346
import Definitions.hex_a7.hex_ea.Def_OAIQ844VE347
import Definitions.hex_09.hex_b4.Def_OAIQ844VE348
import Definitions.hex_0f.hex_0a.Def_OAIQ844VE349
import Definitions.hex_7a.hex_60.Def_OAIQ844VE350

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec27162_8072_1_3052 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_1696 A D κ H c S))) (Nat.mul (nat_lit 65536) ec27162_8072_1_2186) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2924 A D κ H c B S (ec27162_8072_1_1696 A D κ H c S) ec27162_8072_1_2186 (nat_lit 65536) (ec27162_8072_1_3031 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3053 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec27162_8072_1_1696 A D κ H c S)) (Nat.mul (nat_lit 3) ec27162_8072_1_2185) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2927 A D κ H c B S (ec27162_8072_1_1696 A D κ H c S) ec27162_8072_1_2185 (nat_lit 3) (ec27162_8072_1_3030 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3076 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_376) ec27162_8072_1_2330 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_1696 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_376) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2202 ec27162_8072_1_2330) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2929 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_1696 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_376) ec27162_8072_1_2202 ec27162_8072_1_2330 (ec27162_8072_1_3052 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3099 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_253 c)) ec27162_8072_1_2173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_108 H) (ec27162_8072_1_253 c))) (Nat.add ec27162_8072_1_2119 ec27162_8072_1_2173) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_108 H) (ec27162_8072_1_253 c) ec27162_8072_1_2119 ec27162_8072_1_2173 (ec27162_8072_1_3090 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3118 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_946 H c))) (Nat.mul (nat_lit 65536) ec27162_8072_1_2106) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2924 A D κ H c B S (ec27162_8072_1_946 H c) ec27162_8072_1_2106 (nat_lit 65536) (ec27162_8072_1_3108 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3147 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1556 H B) ec27162_8072_1_137) ec27162_8072_1_2593 → @Eq.{1} Real (ec27162_8072_1_2096 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1556 H B) ec27162_8072_1_137) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2098 ec27162_8072_1_2593) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2930 A D κ H c B S (ec27162_8072_1_2096 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1556 H B) ec27162_8072_1_137) ec27162_8072_1_2098 ec27162_8072_1_2593 (ec27162_8072_1_3124 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3164 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec27162_8072_1_1696 A D κ H c S)) ec27162_8072_1_2199 → @Eq.{1} Real (ec27162_8072_1_2036 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec27162_8072_1_1696 A D κ H c S)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2072 ec27162_8072_1_2199) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2930 A D κ H c B S (ec27162_8072_1_2036 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec27162_8072_1_1696 A D κ H c S)) ec27162_8072_1_2072 ec27162_8072_1_2199 (ec27162_8072_1_3151 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3180 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2096 H B)) ec27162_8072_1_2534 → @Eq.{1} Real (ec27162_8072_1_2546 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2096 H B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2045 ec27162_8072_1_2534) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2930 A D κ H c B S (ec27162_8072_1_2546 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2096 H B)) ec27162_8072_1_2045 ec27162_8072_1_2534 (ec27162_8072_1_3167 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3188 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_945 H c) ec27162_8072_1_2002 → @Eq.{1} Real (ec27162_8072_1_945 H c) (ec27162_8072_1_789 H c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2025 ec27162_8072_1_2002) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2922 A D κ H c B S (ec27162_8072_1_789 H c) (ec27162_8072_1_945 H c) ec27162_8072_1_2025 ec27162_8072_1_2002 (ec27162_8072_1_3179 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3202 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_2546 A D κ H c B S) ec27162_8072_1_2038 → @LE.le.{0} Real Real.instLE (ec27162_8072_1_945 H c) (ec27162_8072_1_2546 A D κ H c B S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1997 ec27162_8072_1_2038) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2926 A D κ H c B S (ec27162_8072_1_945 H c) (ec27162_8072_1_2546 A D κ H c B S) ec27162_8072_1_1997 ec27162_8072_1_2038 (ec27162_8072_1_3190 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3218 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec27162_8072_1_1343 B))) (Nat.mul (nat_lit 100) ec27162_8072_1_1913) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2924 A D κ H c B S (ec27162_8072_1_1343 B) ec27162_8072_1_1913 (nat_lit 100) (ec27162_8072_1_3210 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3230 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_108 H) (ec27162_8072_1_253 c))) (Nat.add ec27162_8072_1_2119 ec27162_8072_1_2173) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3099 A D κ H c B S (ec27162_8072_1_3065 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3231 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) B ec27162_8072_1_1781 → @Eq.{1} Real (ec27162_8072_1_1400 B) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1962 ec27162_8072_1_1781) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2930 A D κ H c B S (ec27162_8072_1_1400 B) B ec27162_8072_1_1962 ec27162_8072_1_1781 (ec27162_8072_1_3218 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3242 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_946 H c) ec27162_8072_1_2109 → @Eq.{1} Real (ec27162_8072_1_946 H c) (ec27162_8072_1_572 H c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2562 ec27162_8072_1_2109) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2922 A D κ H c B S (ec27162_8072_1_572 H c) (ec27162_8072_1_946 H c) ec27162_8072_1_2562 ec27162_8072_1_2109 (ec27162_8072_1_3230 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3252 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_153 B) ec27162_8072_1_1977 → @Eq.{1} Real (ec27162_8072_1_153 B) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1780 ec27162_8072_1_1977) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2922 A D κ H c B S B (ec27162_8072_1_153 B) ec27162_8072_1_1780 ec27162_8072_1_1977 (ec27162_8072_1_3241 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3257 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) B ec27162_8072_1_1781 → @LE.le.{0} Real Real.instLE (ec27162_8072_1_1671 A D κ H c S) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1745 ec27162_8072_1_1781) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2926 A D κ H c B S (ec27162_8072_1_1671 A D κ H c S) B ec27162_8072_1_1745 ec27162_8072_1_1781 (ec27162_8072_1_3248 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3261 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_8072_1_2036 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec27162_8072_1_1696 A D κ H c S)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2072 ec27162_8072_1_2199) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3164 A D κ H c B S (ec27162_8072_1_3053 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3262 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2072 ec27162_8072_1_2199) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3261 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_222 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit g in
theorem ec27162_8072_1_3267 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_8072_1_2561) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2561 Bool.false (nat_lit 1638399) (ec27162_8072_1_3262 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3269 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec27162_8072_1_276)) (Nat.mul (nat_lit 10000000000) ec27162_8072_1_1668) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2924 A D κ H c B S ec27162_8072_1_276 ec27162_8072_1_1668 (nat_lit 10000000000) (ec27162_8072_1_3264 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3274 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_1493 ec27162_8072_1_1813 → @Eq.{1} Real ec27162_8072_1_1493 ec27162_8072_1_388 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1694 ec27162_8072_1_1813) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2922 A D κ H c B S ec27162_8072_1_388 ec27162_8072_1_1493 ec27162_8072_1_1694 ec27162_8072_1_1813 (ec27162_8072_1_3269 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3276 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_8072_1_2096 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1556 H B) ec27162_8072_1_137) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2098 ec27162_8072_1_2593) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3147 A D κ H c B S (ec27162_8072_1_3119 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3277 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2098 ec27162_8072_1_2593) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3276 A D κ H c B S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec27162_8072_1_2068 H B) (ec27162_8072_1_1527 H B) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec27162_8072_1_1527 H B) ec27162_8072_1_1124 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl.{1} Bool Bool.true)).1 (ec27162_8072_1_1531 H B).1)

omit g in
theorem ec27162_8072_1_3281 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_8072_1_2692) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2692 Bool.false (nat_lit 1638399) (ec27162_8072_1_3277 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3285 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2795 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2695 ec27162_8072_1_2795) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2695 ec27162_8072_1_2795 Bool.false Bool.true (ec27162_8072_1_3281 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3300 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_8072_1_945 H c) (ec27162_8072_1_2546 A D κ H c B S) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1997 ec27162_8072_1_2038) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3202 A D κ H c B S (ec27162_8072_1_3168 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3301 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_8072_1_946 H c) (ec27162_8072_1_572 H c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2562 ec27162_8072_1_2109) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3242 A D κ H c B S (ec27162_8072_1_3109 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3302 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2562 ec27162_8072_1_2109) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3301 A D κ H c B S (ec27162_8072_1_2247 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3304 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_8072_1_945 H c) (ec27162_8072_1_789 H c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2025 ec27162_8072_1_2002) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3188 A D κ H c B S (ec27162_8072_1_3189 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3305 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2025 ec27162_8072_1_2002) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3304 A D κ H c B S (ec27162_8072_1_798 H c)

omit g in
theorem ec27162_8072_1_3306 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 80530636799)) ec27162_8072_1_2682) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2682 Bool.false (nat_lit 80530636799) (ec27162_8072_1_3302 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3307 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_8072_1_2491) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2491 Bool.false (nat_lit 1638399) (ec27162_8072_1_3305 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3309 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2565 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2500 ec27162_8072_1_2565) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2500 ec27162_8072_1_2565 Bool.false Bool.false (ec27162_8072_1_3307 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3312 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_8072_1_153 B) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1780 ec27162_8072_1_1977) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3252 A D κ H c B S (ec27162_8072_1_3199 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3313 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1780 ec27162_8072_1_1977) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3312 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).2

omit g in
theorem ec27162_8072_1_3316 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 80530636799)) ec27162_8072_1_2422) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2422 Bool.false (nat_lit 80530636799) (ec27162_8072_1_3313 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3319 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2746 ec27162_8072_1_2691) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3266 H c B (ec27162_8072_1_3197 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3320 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_8072_1_1400 B) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1962 ec27162_8072_1_1781) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3231 A D κ H c B S (ec27162_8072_1_3239 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3321 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1962 ec27162_8072_1_1781) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3320 A D κ H c B S (ec27162_8072_1_2289 B)

omit g in
theorem ec27162_8072_1_3322 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2744 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2438 ec27162_8072_1_2744) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2438 ec27162_8072_1_2744 Bool.false Bool.false (ec27162_8072_1_3316 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3323 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 12287)) ec27162_8072_1_2414) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2414 Bool.false (nat_lit 12287) (ec27162_8072_1_3321 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3326 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2882 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2863 ec27162_8072_1_2882) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2863 ec27162_8072_1_2882 Bool.false Bool.false (ec27162_8072_1_3319 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3328 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_8072_1_2546 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2096 H B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2045 ec27162_8072_1_2534) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3180 A D κ H c B S (ec27162_8072_1_3282 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3329 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_8072_1_1671 A D κ H c S) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1745 ec27162_8072_1_1781) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3257 A D κ H c B S (ec27162_8072_1_3239 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3335 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_8072_1_1493 ec27162_8072_1_388 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1694 ec27162_8072_1_1813) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3274 A D κ H c B S (ec27162_8072_1_3234 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3336 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1694 ec27162_8072_1_1813) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3335 A D κ H c B S ec27162_8072_1_2159

omit g in
theorem ec27162_8072_1_3338 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 80530624436)) ec27162_8072_1_2351) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2351 Bool.false (nat_lit 80530624436) (ec27162_8072_1_3336 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3340 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2439 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2379 ec27162_8072_1_2439) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2379 ec27162_8072_1_2439 Bool.false Bool.false (ec27162_8072_1_3338 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3344 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_7 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add c ec27162_8072_1_376) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2258 ec27162_8072_1_2374) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2929 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_7 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add c ec27162_8072_1_376) ec27162_8072_1_2258 ec27162_8072_1_2374 (ec27162_8072_1_2924 A D κ H c B S (ec27162_8072_1_7 c) ec27162_8072_1_2238 (nat_lit 65536) (ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1580 (ec27162_8072_1_7 c) (ec27162_8072_1_2910 A D κ H c B S) (ec27162_8072_1_2968 A D κ H c B S))) (ec27162_8072_1_3332 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3345 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2258 ec27162_8072_1_2374) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3344 A D κ H c B S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false c).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c (ec27162_8072_1_1147 A D κ H c B K g)))

omit g in
theorem ec27162_8072_1_3347 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1228799)) ec27162_8072_1_2651) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2651 Bool.true (nat_lit 1228799) (ec27162_8072_1_3345 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3362 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_1696 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_376) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2202 ec27162_8072_1_2330) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3076 A D κ H c B S (ec27162_8072_1_3339 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3363 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2202 ec27162_8072_1_2330) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3362 A D κ H c B S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_8072_1_1671 A D κ H c S)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec27162_8072_1_1641 A D κ H c S)).1)

omit g in
theorem ec27162_8072_1_3364 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 74)) ec27162_8072_1_2632) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2632 Bool.true (nat_lit 74) (ec27162_8072_1_3363 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3365 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2654 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2637 ec27162_8072_1_2654) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2637 ec27162_8072_1_2654 Bool.true Bool.true (ec27162_8072_1_3364 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3367 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2500 ec27162_8072_1_2565) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3309 A D κ H c B S (ec27162_8072_1_3267 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3388 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2379 ec27162_8072_1_2439) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3340 A D κ H c B S (ec27162_8072_1_3323 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3390 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2819 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2678 ec27162_8072_1_2819) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2678 ec27162_8072_1_2819 Bool.false Bool.false (ec27162_8072_1_3388 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3391 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2438 ec27162_8072_1_2744) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3322 A D κ H c B S (ec27162_8072_1_3367 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3392 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2637 ec27162_8072_1_2654) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3365 A D κ H c B S (ec27162_8072_1_3347 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3394 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2695 ec27162_8072_1_2795) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3285 A D κ H c B S (ec27162_8072_1_3392 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3453 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2678 ec27162_8072_1_2819) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3390 A D κ H c B S (ec27162_8072_1_3391 A D κ H c B S)

omit g in
theorem ec27162_8072_1_4283 :
    ∀ (H c B T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_4274 H c B T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H c B T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_4274 H c B T)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

@[reducible] noncomputable def ec24948_5651_1_287 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_272

@[reducible] noncomputable def ec24948_5651_1_295 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_272

@[reducible] noncomputable def ec24948_5651_1_300 :
    Nat :=
  ec24948_5651_1_295 (nat_lit 1)

@[reducible] noncomputable def ec24948_5651_1_371 :
    Nat :=
  ec24948_5651_1_287 ec24948_5651_1_146

theorem ec24948_5651_1_1059 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)

theorem ec24948_5651_1_1063 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_272 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)

theorem ec24948_5651_1_1064 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_272 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)

theorem ec24948_5651_1_1076 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5651_1_1061 g T)

theorem ec24948_5651_1_1077 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1061 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1061 g T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5651_1_1061 g T)

theorem ec24948_5651_1_1103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_560 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5651_1_66 (ec24948_5651_1_560 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) ec24948_5651_1_226 ec24948_5651_1_264 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5651_1_560 g) (ec24948_5651_1_560 g)) (@Eq.{1} Real (ec24948_5651_1_560 g) (ec24948_5651_1_560 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5651_1_560 g) (ec24948_5651_1_560 g)) (@Eq.{1} Real (ec24948_5651_1_560 g) (ec24948_5651_1_560 g))) (ec24948_5651_1_409 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5651_1_560 g) (ec24948_5651_1_499 g _a)) ec24948_5651_1_483)) (@Eq.refl.{1} Real (ec24948_5651_1_560 g)))

theorem ec24948_5651_1_1104 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_573 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5651_1_66 (ec24948_5651_1_573 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec24948_5651_1_226 ec24948_5651_1_264 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5651_1_573 g) (ec24948_5651_1_573 g)) (@Eq.{1} Real (ec24948_5651_1_573 g) (ec24948_5651_1_573 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5651_1_573 g) (ec24948_5651_1_573 g)) (@Eq.{1} Real (ec24948_5651_1_573 g) (ec24948_5651_1_573 g))) (ec24948_5651_1_409 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5651_1_573 g) (ec24948_5651_1_501 g _a)) ec24948_5651_1_483)) (@Eq.refl.{1} Real (ec24948_5651_1_573 g)))

theorem ec24948_5651_1_1105 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_561 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5651_1_66 (ec24948_5651_1_561 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) ec24948_5651_1_226 ec24948_5651_1_264 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5651_1_561 g) (ec24948_5651_1_561 g)) (@Eq.{1} Real (ec24948_5651_1_561 g) (ec24948_5651_1_561 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5651_1_561 g) (ec24948_5651_1_561 g)) (@Eq.{1} Real (ec24948_5651_1_561 g) (ec24948_5651_1_561 g))) (ec24948_5651_1_409 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5651_1_561 g) (ec24948_5651_1_500 g _a)) ec24948_5651_1_483)) (@Eq.refl.{1} Real (ec24948_5651_1_561 g)))

theorem ec24948_5651_1_1106 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5651_1_564 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @ec24948_5651_1_66 (ec24948_5651_1_564 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec24948_5651_1_226 ec24948_5651_1_264 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5651_1_564 g) (ec24948_5651_1_564 g)) (@Eq.{1} Real (ec24948_5651_1_564 g) (ec24948_5651_1_564 g)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5651_1_564 g) (ec24948_5651_1_564 g)) (@Eq.{1} Real (ec24948_5651_1_564 g) (ec24948_5651_1_564 g))) (ec24948_5651_1_409 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5651_1_564 g) (ec24948_5651_1_494 g _a)) ec24948_5651_1_483)) (@Eq.refl.{1} Real (ec24948_5651_1_564 g)))

theorem ec24948_5651_1_1112 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_633 g T) (ec24948_5651_1_633 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Eq.mpr.{0} (@Eq.{1} Real (ec24948_5651_1_633 g T) (ec24948_5651_1_633 g T)) (@Eq.{1} Real (ec24948_5651_1_633 g T) (ec24948_5651_1_633 g T)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5651_1_633 g T) (ec24948_5651_1_633 g T)) (@Eq.{1} Real (ec24948_5651_1_633 g T) (ec24948_5651_1_633 g T))) (ec24948_5651_1_409 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5651_1_633 g T) (ec24948_5651_1_565 g T _a)) ec24948_5651_1_483)) (@Eq.refl.{1} Real (ec24948_5651_1_633 g T))

theorem ec24948_5651_1_1138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5651_1_229 ec24948_5651_1_227) (ec24948_5651_1_740 g T)) (ec24948_5651_1_741 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec24948_5651_1_59 ec24948_5651_1_229 ec24948_5651_1_227 (ec24948_5651_1_740 g T) (ec24948_5651_1_741 g T) ec24948_5651_1_227 (ec24948_5651_1_741 g T) (@ec24948_5651_1_45 ec24948_5651_1_229 (ec24948_5651_1_633 g T) ec24948_5651_1_227 (ec24948_5651_1_638 g T) ec24948_5651_1_227 (ec24948_5651_1_741 g T) (@ec24948_5651_1_29 ec24948_5651_1_229 ec24948_5651_1_241 ec24948_5651_1_229 (ec24948_5651_1_260 g T) ec24948_5651_1_226 ec24948_5651_1_835) (ec24948_5651_1_34 ec24948_5651_1_229) (ec24948_5651_1_749 g T)) (ec24948_5651_1_42 (ec24948_5651_1_740 g T)) (ec24948_5651_1_749 g T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


