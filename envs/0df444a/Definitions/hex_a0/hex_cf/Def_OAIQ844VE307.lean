-- Prove2me | Definitions.hex_a0.hex_cf.Def_OAIQ844VE307
-- name    : OAIQ844VE307
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:21:33.165852+00:00
-- url     : https://prove2.me/theorems/a0cf6e0e-4f7b-5064-ae51-a50a3c9f57b1
-- title:
--   Definitions bundle OAIQ844VE307 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 103 declarations of OpenAI's Lean: 42 definitions and 61 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1510`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1511`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1512`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1513`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1514`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1515`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1516`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1517`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1518`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1519`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1520`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1521`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1522`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1524`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1525`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1527`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1528`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1529`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1530`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1531`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1532`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1533`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1535`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1536`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1537`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1538`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1539`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1540`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1541`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1543`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1544`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1545`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1546`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1549`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1550`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1551`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1554`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1557`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1558`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1559` and 2 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE291`, `OAIQ844VE293`, `OAIQ844VE294`, `OAIQ844VE295` and `OAIQ844VE296` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE315`, `OAIQ844VE327` and `OAIQ844VE328`.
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
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_51.hex_3a.Def_OAIQ844VE291
import Definitions.hex_43.hex_0f.Def_OAIQ844VE293
import Definitions.hex_5f.hex_26.Def_OAIQ844VE294
import Definitions.hex_1d.hex_04.Def_OAIQ844VE295
import Definitions.hex_74.hex_52.Def_OAIQ844VE296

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
theorem ec27162_7006_1_2170 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_1093 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_7006_1_979 B K)) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec27162_7006_1_1093 B K) (ec27162_7006_1_979 B K) (ec27162_7006_1_1089 B K (ec27162_7006_1_2168 A D κ H c B K g))

omit g in
theorem ec27162_7006_1_2206 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec27162_7006_1_707 (ec27162_7006_1_2030 A D κ H c B K S) ec27162_7006_1_68 (ec27162_7006_1_837 A D κ H c S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2035 A D κ H c B K S ec27162_7006_1_68 (ec27162_7006_1_702 A D κ H c S) (ec27162_7006_1_837 A D κ H c S) (ec27162_7006_1_2203 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2218 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_770 ec27162_7006_1_1166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_7006_1_1125 B K) ec27162_7006_1_770) (Nat.add ec27162_7006_1_1421 ec27162_7006_1_1166) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2109 A D κ H c B K S (ec27162_7006_1_1125 B K) ec27162_7006_1_770 ec27162_7006_1_1421 ec27162_7006_1_1166 (ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_918 (ec27162_7006_1_1125 B K) (ec27162_7006_1_2060 A D κ H c B K S) (ec27162_7006_1_2200 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2222 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_1017 B K) ec27162_7006_1_1382 → @Eq.{1} Real (ec27162_7006_1_1125 B K) (ec27162_7006_1_1017 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1420 ec27162_7006_1_1382) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2115 A D κ H c B K S (ec27162_7006_1_1125 B K) (ec27162_7006_1_1017 B K) ec27162_7006_1_1420 ec27162_7006_1_1382 (ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_918 (ec27162_7006_1_1125 B K) (ec27162_7006_1_2060 A D κ H c B K S) (ec27162_7006_1_2200 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2270 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_81 H) ec27162_7006_1_1442 → @Eq.{1} Real (ec27162_7006_1_151 H) (ec27162_7006_1_81 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1385 ec27162_7006_1_1442) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2115 A D κ H c B K S (ec27162_7006_1_151 H) (ec27162_7006_1_81 H) ec27162_7006_1_1385 ec27162_7006_1_1442 (ec27162_7006_1_2233 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2412 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_151 H) (ec27162_7006_1_81 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1385 ec27162_7006_1_1442) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2270 A D κ H c B K S (ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_958 (ec27162_7006_1_56 H) (ec27162_7006_1_2079 A D κ H c B K S) (ec27162_7006_1_2164 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2413 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1385 ec27162_7006_1_1442) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2412 A D κ H c B K S (ec27162_7006_1_75 H)

omit g in
theorem ec27162_7006_1_2421 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_7006_1_761 A D κ H c S) (ec27162_7006_1_504 A H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2034 A D κ H c B K S) (Nat.add ec27162_7006_1_747 ec27162_7006_1_803) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2037 A D κ H c B K S (ec27162_7006_1_761 A D κ H c S) (ec27162_7006_1_504 A H) ec27162_7006_1_747 ec27162_7006_1_803 (ec27162_7006_1_2033 A D κ H c B K S (nat_lit 1) (ec27162_7006_1_761 A D κ H c S) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec27162_7006_1_2206 A D κ H c B K S)) (ec27162_7006_1_2036 A D κ H c B K S ec27162_7006_1_119 (ec27162_7006_1_504 A H) (ec27162_7006_1_1175 A D κ H c S) (ec27162_7006_1_2199 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2444 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1720) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1720 Bool.false (nat_lit 12799) (ec27162_7006_1_2413 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2497 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1709 A D κ H c B K S) (Nat.add ec27162_7006_1_427 ec27162_7006_1_584) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_1712 A D κ H c B K S ec27162_7006_1_295 (ec27162_7006_1_126 B) ec27162_7006_1_427 ec27162_7006_1_584 (ec27162_7006_1_1711 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_359 (nat_lit 5865) (ec27162_7006_1_1704 A D κ H c B K S (nat_lit 1) ec27162_7006_1_157 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_7006_1_1995 A D κ H c B K S))) (ec27162_7006_1_1713 A D κ H c B K S (ec27162_7006_1_54 B) ec27162_7006_1_495 (nat_lit 256) (ec27162_7006_1_1708 A D κ H c B K S ec27162_7006_1_15 (ec27162_7006_1_54 B) ec27162_7006_1_419 (ec27162_7006_1_1944 A D κ H c B K S))) (ec27162_7006_1_2459 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2498 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1709 A D κ H c B K S) ec27162_7006_1_843 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_1709 A D κ H c B K S) (Nat.add ec27162_7006_1_790 ec27162_7006_1_843) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_7006_1_1709 A D κ H c B K S) ec27162_7006_1_790 ec27162_7006_1_843 Bool.true Bool.true (ec27162_7006_1_2497 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2529 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_1125 B K) (ec27162_7006_1_1017 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1420 ec27162_7006_1_1382) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2222 A D κ H c B K S (ec27162_7006_1_2292 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2530 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_1384 B K) ec27162_7006_1_1650 → @LT.lt.{0} Real Real.instLT (ec27162_7006_1_1151 B K) (ec27162_7006_1_1384 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1295 ec27162_7006_1_1650) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2112 A D κ H c B K S (ec27162_7006_1_1151 B K) (ec27162_7006_1_1384 B K) ec27162_7006_1_1295 ec27162_7006_1_1650 (ec27162_7006_1_2506 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2535 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1051716) ec27162_7006_1_984 (ec27162_7006_1_2084 A D κ H c B K S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_7006_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_7006_1_984 ec27162_7006_1_336) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_336 ec27162_7006_1_97 ec27162_7006_1_1350 (ec27162_7006_1_2519 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2559 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1383 ec27162_7006_1_1358) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2510 A D κ H c B K S (ec27162_7006_1_2170 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2566 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_7006_1_740) (Nat.mul (nat_lit 100) ec27162_7006_1_1102) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2118 A D κ H c B K S (nat_lit 100) (ec27162_7006_1_2552 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2574 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec27162_7006_1_97) (Nat.mul (nat_lit 256) ec27162_7006_1_1187) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2116 A D κ H c B K S ec27162_7006_1_97 ec27162_7006_1_1187 (nat_lit 256) (ec27162_7006_1_2557 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2582 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1685) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2095 A D κ H c B K S ec27162_7006_1_1685 Bool.false (nat_lit 12799) (ec27162_7006_1_2559 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2585 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1420 ec27162_7006_1_1382) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2529 A D κ H c B K S (ec27162_7006_1_2170 A D κ H c B K g)

omit g in
theorem ec27162_7006_1_2599 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (ec27162_7006_1_78 K) ec27162_7006_1_1220 → @Eq.{1} Real (ec27162_7006_1_175 K) (ec27162_7006_1_78 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1158 ec27162_7006_1_1220) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2115 A D κ H c B K S (ec27162_7006_1_175 K) (ec27162_7006_1_78 K) ec27162_7006_1_1158 ec27162_7006_1_1220 (ec27162_7006_1_2575 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2602 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_1090 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1690 ec27162_7006_1_1090) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2098 A D κ H c B K S ec27162_7006_1_1690 ec27162_7006_1_1090 Bool.false Bool.true (ec27162_7006_1_2582 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2605 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1700) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1700 Bool.false (nat_lit 12799) (ec27162_7006_1_2585 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2618 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_7006_1_740)) (Nat.mul (nat_lit 594) ec27162_7006_1_1131) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2111 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_1131 (nat_lit 594) (ec27162_7006_1_2597 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2622 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_89 ec27162_7006_1_1431 → @Eq.{1} Real ec27162_7006_1_89 ec27162_7006_1_740 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1131 ec27162_7006_1_1431) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2110 A D κ H c B K S ec27162_7006_1_740 ec27162_7006_1_89 ec27162_7006_1_1131 ec27162_7006_1_1431 (ec27162_7006_1_2597 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2629 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1121 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1715 ec27162_7006_1_1121) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1715 ec27162_7006_1_1121 Bool.false Bool.true (ec27162_7006_1_2605 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2636 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_180 ec27162_7006_1_1218 → @LE.le.{0} Real Real.instLE ec27162_7006_1_773 ec27162_7006_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1154 ec27162_7006_1_1218) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2113 A D κ H c B K S ec27162_7006_1_773 ec27162_7006_1_180 ec27162_7006_1_1154 ec27162_7006_1_1218 (ec27162_7006_1_2618 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2658 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec27162_7006_1_157)) (Nat.mul (nat_lit 69) ec27162_7006_1_1060) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2111 A D κ H c B K S ec27162_7006_1_157 ec27162_7006_1_1060 (nat_lit 69) (ec27162_7006_1_2649 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2664 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_171 ec27162_7006_1_97)) (Nat.add ec27162_7006_1_1416 ec27162_7006_1_1138) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_171 ec27162_7006_1_97 ec27162_7006_1_1416 ec27162_7006_1_1138 (ec27162_7006_1_2097 A D κ H c B K S ec27162_7006_1_89 ec27162_7006_1_1397 (nat_lit 1) (ec27162_7006_1_2089 A D κ H c B K S ec27162_7006_1_911 ec27162_7006_1_89 (ec27162_7006_1_2074 A D κ H c B K S) (ec27162_7006_1_2185 A D κ H c B K S))) (ec27162_7006_1_2535 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2667 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add (nat_lit 0) ec27162_7006_1_1050) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2112 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_7006_1_157 (nat_lit 0) ec27162_7006_1_1050 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_7006_1_2104 A D κ H c B K S)) (ec27162_7006_1_2648 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2668 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add (nat_lit 0) ec27162_7006_1_1050) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2667 A D κ H c B K S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec27162_7006_1_2669 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_85 ec27162_7006_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1450 ec27162_7006_1_1107) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2115 A D κ H c B K S ec27162_7006_1_85 ec27162_7006_1_148 ec27162_7006_1_1450 ec27162_7006_1_1107 (ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_995 ec27162_7006_1_85 (ec27162_7006_1_2087 A D κ H c B K S) (ec27162_7006_1_2108 A D κ H c B K S)) (ec27162_7006_1_2614 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2670 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1450 ec27162_7006_1_1107) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2669 A D κ H c B K S ec27162_7006_1_39

omit g in
theorem ec27162_7006_1_2671 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_762 ec27162_7006_1_1167 → @LT.lt.{0} Real Real.instLT ec27162_7006_1_270 ec27162_7006_1_762 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1081 ec27162_7006_1_1167) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2112 A D κ H c B K S ec27162_7006_1_270 ec27162_7006_1_762 ec27162_7006_1_1081 ec27162_7006_1_1167 (ec27162_7006_1_2658 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2675 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2090 A D κ H c B K S) ec27162_7006_1_86 ec27162_7006_1_1071 → @Eq.{1} Real ec27162_7006_1_86 ec27162_7006_1_480 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2090 A D κ H c B K S) (Nat.add ec27162_7006_1_1638 ec27162_7006_1_1071) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2099 A D κ H c B K S ec27162_7006_1_480 ec27162_7006_1_86 ec27162_7006_1_1638 ec27162_7006_1_1071 (ec27162_7006_1_2664 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2676 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 2828)) ec27162_7006_1_1074) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1074 Bool.true (nat_lit 2828) (ec27162_7006_1_2668 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2677 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1665) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1665 Bool.false (nat_lit 12799) (ec27162_7006_1_2670 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2680 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec27162_7006_1_171 ec27162_7006_1_97)) (Nat.add ec27162_7006_1_1439 ec27162_7006_1_1191) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_171 ec27162_7006_1_97 ec27162_7006_1_1439 ec27162_7006_1_1191 (ec27162_7006_1_2111 A D κ H c B K S ec27162_7006_1_89 ec27162_7006_1_1433 (nat_lit 1) (ec27162_7006_1_2105 A D κ H c B K S ec27162_7006_1_939 ec27162_7006_1_89 (ec27162_7006_1_2077 A D κ H c B K S) (ec27162_7006_1_2186 A D κ H c B K S))) (ec27162_7006_1_2555 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2684 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1893 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1671 ec27162_7006_1_1893) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1671 ec27162_7006_1_1893 Bool.false Bool.false (ec27162_7006_1_2677 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2687 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_89 ec27162_7006_1_740 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1131 ec27162_7006_1_1431) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2622 A D κ H c B K S (ec27162_7006_1_2107 A D κ H c B K S ec27162_7006_1_939 ec27162_7006_1_89 (ec27162_7006_1_2077 A D κ H c B K S) (ec27162_7006_1_2186 A D κ H c B K S))

omit g in
theorem ec27162_7006_1_2688 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1131 ec27162_7006_1_1431) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2687 A D κ H c B K S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit g in
theorem ec27162_7006_1_2689 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_86 ec27162_7006_1_1099 → @Eq.{1} Real ec27162_7006_1_86 ec27162_7006_1_480 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1673 ec27162_7006_1_1099) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2110 A D κ H c B K S ec27162_7006_1_480 ec27162_7006_1_86 ec27162_7006_1_1673 ec27162_7006_1_1099 (ec27162_7006_1_2680 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2698 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1657) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1657 Bool.false (nat_lit 12799) (ec27162_7006_1_2688 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2738 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_7006_1_175 K) (ec27162_7006_1_78 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1158 ec27162_7006_1_1220) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2599 A D κ H c B K S (ec27162_7006_1_2541 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2739 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1158 ec27162_7006_1_1220) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2738 A D κ H c B K S (ec27162_7006_1_76 K)

omit g in
theorem ec27162_7006_1_2743 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1564) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1564 Bool.false (nat_lit 12799) (ec27162_7006_1_2739 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2748 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1667 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1583 ec27162_7006_1_1667) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1583 ec27162_7006_1_1667 Bool.false Bool.false (ec27162_7006_1_2743 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2754 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE ec27162_7006_1_773 ec27162_7006_1_180 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1154 ec27162_7006_1_1218) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2636 A D κ H c B K S (ec27162_7006_1_2574 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2755 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1154 ec27162_7006_1_1218) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2754 A D κ H c B K S ec27162_7006_1_518

omit g in
theorem ec27162_7006_1_2762 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 49)) ec27162_7006_1_1566) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1566 Bool.false (nat_lit 49) (ec27162_7006_1_2755 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2789 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1715 ec27162_7006_1_1121) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2629 A D κ H c B K S g (ec27162_7006_1_2676 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2797 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_7006_1_86 ec27162_7006_1_480 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1673 ec27162_7006_1_1099) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2689 A D κ H c B K S (ec27162_7006_1_2616 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2798 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1673 ec27162_7006_1_1099) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2797 A D κ H c B K S ec27162_7006_1_503

omit g in
theorem ec27162_7006_1_2800 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1870 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1793 ec27162_7006_1_1870) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1793 ec27162_7006_1_1870 Bool.true Bool.true (ec27162_7006_1_2789 A D κ H c B K S g)

omit g in
theorem ec27162_7006_1_2804 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_7006_1_1772) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2117 A D κ H c B K S ec27162_7006_1_1772 Bool.false (nat_lit 12799) (ec27162_7006_1_2798 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2806 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1580 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1777 ec27162_7006_1_1580) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1777 ec27162_7006_1_1580 Bool.false Bool.false (ec27162_7006_1_2804 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2832 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1583 ec27162_7006_1_1667) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2748 A D κ H c B K S (ec27162_7006_1_2698 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2833 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) ec27162_7006_1_1943 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1848 ec27162_7006_1_1943) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2114 A D κ H c B K S ec27162_7006_1_1848 ec27162_7006_1_1943 Bool.false Bool.false (ec27162_7006_1_2832 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2838 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1777 ec27162_7006_1_1580) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2806 A D κ H c B K S (ec27162_7006_1_2762 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2851 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1671 ec27162_7006_1_1893) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2684 A D κ H c B K S (ec27162_7006_1_2838 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_2856 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_7006_1_2104 A D κ H c B K S) (Nat.add ec27162_7006_1_1848 ec27162_7006_1_1943) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_7006_1_2833 A D κ H c B K S (ec27162_7006_1_2851 A D κ H c B K S)

omit g in
theorem ec27162_7006_1_3044 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B) → @LT.lt.{0} Real Real.instLT ec27162_7006_1_295 (ec27162_7006_1_1556 A D κ H c B K S) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real Real.instLE (ec27162_7006_1_1582 A D κ H c B K S) B)) ↦ ec27162_7006_1_2181 A D κ H c B K S (ec27162_7006_1_2160 A D κ H c B K S g (ec27162_7006_1_1926 A D κ H c B K S (ec27162_7006_1_2184 A D κ H c B K S (ec27162_7006_1_2152 A D κ H c B K S (ec27162_7006_1_2498 A D κ H c B K S g (ec27162_7006_1_1761 A D κ H c B K S (ec27162_7006_1_2131 A D κ H c B K S (ec27162_7006_1_3041 A D κ H c B K S g h)))))) (ec27162_7006_1_1905 A D κ H c B K S (ec27162_7006_1_2183 A D κ H c B K S (ec27162_7006_1_3042 A D κ H c B K S g h)))))

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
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

@[reducible] noncomputable def ec73979_3284_1_1510 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1427 g p hp

@[reducible] noncomputable def ec73979_3284_1_1511 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1381 g T p

@[reducible] noncomputable def ec73979_3284_1_1512 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1413 g T p

@[reducible] noncomputable def ec73979_3284_1_1513 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1425 g T p

@[reducible] noncomputable def ec73979_3284_1_1514 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1379 g T p

@[reducible] noncomputable def ec73979_3284_1_1515 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1409 g p hp

@[reducible] noncomputable def ec73979_3284_1_1516 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1393 g T p

@[reducible] noncomputable def ec73979_3284_1_1517 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1429 g T p

@[reducible] noncomputable def ec73979_3284_1_1518 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1416 g p hp

@[reducible] noncomputable def ec73979_3284_1_1519 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1394 g T p

@[reducible] noncomputable def ec73979_3284_1_1520 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1395 g T p

@[reducible] noncomputable def ec73979_3284_1_1521 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1418 g T p

@[reducible] noncomputable def ec73979_3284_1_1522 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp)) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@ec73979_3284_1_115 g ec73979_3284_1_31) (ec73979_3284_1_720 p hp) (ec73979_3284_1_217 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1420 g p hp

@[reducible] noncomputable def ec73979_3284_1_1524 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1432 g p hp

@[reducible] noncomputable def ec73979_3284_1_1525 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulOne.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1400 g p hp

@[reducible] noncomputable def ec73979_3284_1_1527 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1410 g T p

@[reducible] noncomputable def ec73979_3284_1_1528 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1421 g T p

@[reducible] noncomputable def ec73979_3284_1_1529 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → MulZeroOneClass.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1419 g p hp

@[reducible] noncomputable def ec73979_3284_1_1530 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Semiring.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1396 g p hp

@[reducible] noncomputable def ec73979_3284_1_1531 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → Int → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1380 g p hp

@[reducible] noncomputable def ec73979_3284_1_1532 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Monoid.{0} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1414 g p hp

@[reducible] noncomputable def ec73979_3284_1_1533 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Nat → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1390 g p hp

@[reducible] noncomputable def ec73979_3284_1_1535 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1399 g p hp

@[reducible] noncomputable def ec73979_3284_1_1536 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1397 g p hp

@[reducible] noncomputable def ec73979_3284_1_1537 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1382 g T p

@[reducible] noncomputable def ec73979_3284_1_1538 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1402 g T p

@[reducible] noncomputable def ec73979_3284_1_1539 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1415 g T p

@[reducible] noncomputable def ec73979_3284_1_1540 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1388 g T p

@[reducible] noncomputable def ec73979_3284_1_1541 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1428 g T p

@[reducible] noncomputable def ec73979_3284_1_1543 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) Int.instCommSemiring (ec73979_3284_1_201 g) (ec73979_3284_1_761 g p hp) (ec73979_3284_1_223 g) (ec73979_3284_1_762 g p hp)) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1412 g p hp

@[reducible] noncomputable def ec73979_3284_1_1544 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1411 g T p

@[reducible] noncomputable def ec73979_3284_1_1545 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1403 g T p

@[reducible] noncomputable def ec73979_3284_1_1546 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1401 g T p

@[reducible] noncomputable def ec73979_3284_1_1549 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1408 g T p

@[reducible] noncomputable def ec73979_3284_1_1550 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1391 g p hp

@[reducible] noncomputable def ec73979_3284_1_1551 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1424 g T p

@[reducible] noncomputable def ec73979_3284_1_1554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1431 g T p

@[reducible] noncomputable def ec73979_3284_1_1557 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1386 g p hp

@[reducible] noncomputable def ec73979_3284_1_1558 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1430 g T p

@[reducible] noncomputable def ec73979_3284_1_1559 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → Fact (Nat.Prime p) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p)) → Real → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@CommRing.toCommSemiring.{0} (ZMod p) (ZMod.commRing p)) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1378 g p hp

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

@[reducible] noncomputable def ec74239_1547_1_231 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 319)) ec74239_1547_1_217

@[reducible] noncomputable def ec74239_1547_1_406 :
    Nat :=
  Nat.add ec74239_1547_1_231 ec74239_1547_1_311

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


