-- Prove2me | Definitions.hex_7a.hex_60.Def_OAIQ844VE350
-- name    : OAIQ844VE350
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:57:50.129806+00:00
-- url     : https://prove2.me/theorems/7a601497-a68f-5cfa-ad11-c9f4f8a97597
-- title:
--   Definitions bundle OAIQ844VE350 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 101 declarations of OpenAI's Lean: 27 definitions and 74 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1569`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1570`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1571`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1572`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1573`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1574`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1575`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1576`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1577`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1578`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1579`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1580`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1581`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_3284_1_1582`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_307`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_319`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_383`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_394`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_402`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_436`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_452`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_464`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_504`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_511`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_557`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_584`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1547_1_586`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE335`, `OAIQ844VE336`, `OAIQ844VE337`, `OAIQ844VE338` and `OAIQ844VE339` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE359`, `OAIQ844VE361` and `OAIQ844VE362`.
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
import Definitions.hex_09.hex_77.Def_OAIQ844VE335
import Definitions.hex_9b.hex_55.Def_OAIQ844VE336
import Definitions.hex_a7.hex_8f.Def_OAIQ844VE337
import Definitions.hex_4f.hex_d0.Def_OAIQ844VE338
import Definitions.hex_27.hex_a9.Def_OAIQ844VE339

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

include g

/-! ## Target -/

omit g in
theorem ec27162_8072_1_2935 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_276 ec27162_8072_1_1681 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_1681) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2927 A D κ H c B S ec27162_8072_1_276 ec27162_8072_1_1681

omit g in
theorem ec27162_8072_1_3000 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_263 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1431 ec27162_8072_1_311) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2846 H c B ec27162_8072_1_311 (ec27162_8072_1_263 B) (ec27162_8072_1_2221 H B) (ec27162_8072_1_2994 H c B)

omit g in
theorem ec27162_8072_1_3010 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_1179) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1431 ec27162_8072_1_179) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2846 H c B ec27162_8072_1_179 ec27162_8072_1_1179 (ec27162_8072_1_1835 H B) (ec27162_8072_1_2999 H c B)

omit g in
theorem ec27162_8072_1_3012 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_109 B)) ec27162_8072_1_1651 → @Eq.{1} Real (ec27162_8072_1_263 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_109 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1617 ec27162_8072_1_1651) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2855 H c B (ec27162_8072_1_263 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_109 B)) ec27162_8072_1_1617 ec27162_8072_1_1651 (ec27162_8072_1_3000 H c B)

omit g in
theorem ec27162_8072_1_3014 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_137 ec27162_8072_1_2220 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1556 H B) ec27162_8072_1_137) (Nat.add ec27162_8072_1_2203 ec27162_8072_1_2220) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2923 A D κ H c B S (ec27162_8072_1_1556 H B) ec27162_8072_1_137 ec27162_8072_1_2203 ec27162_8072_1_2220 (ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1471 (ec27162_8072_1_1556 H B) (ec27162_8072_1_2905 A D κ H c B S) (ec27162_8072_1_2988 A D κ H c B S))

omit g in
theorem ec27162_8072_1_3023 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_1537 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1431 ec27162_8072_1_47) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2846 H c B ec27162_8072_1_47 (ec27162_8072_1_1537 H B) ec27162_8072_1_631 (ec27162_8072_1_3011 H c B)

omit g in
theorem ec27162_8072_1_3024 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_47 ec27162_8072_1_631 :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_47 (ec27162_8072_1_1537 H B) ec27162_8072_1_631 (ec27162_8072_1_3011 H c B)

omit g in
theorem ec27162_8072_1_3026 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec27162_8072_1_1179) (Nat.mul (nat_lit 100) ec27162_8072_1_1572) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2871 H c B (nat_lit 100) (ec27162_8072_1_3009 H c B)

omit g in
theorem ec27162_8072_1_3027 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec27162_8072_1_1179)) (Nat.mul (nat_lit 594) ec27162_8072_1_1557) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2859 H c B ec27162_8072_1_1179 ec27162_8072_1_1557 (nat_lit 594) (ec27162_8072_1_3010 H c B)

omit g in
theorem ec27162_8072_1_3029 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) ec27162_8072_1_137 ec27162_8072_1_2026 → @Eq.{1} Real ec27162_8072_1_137 ec27162_8072_1_1179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1557 ec27162_8072_1_2026) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2857 H c B ec27162_8072_1_1179 ec27162_8072_1_137 ec27162_8072_1_1557 ec27162_8072_1_2026 (ec27162_8072_1_3010 H c B)

omit g in
theorem ec27162_8072_1_3030 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_1696 A D κ H c S) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1414) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1414 (ec27162_8072_1_1696 A D κ H c S) (ec27162_8072_1_2902 A D κ H c B S) (ec27162_8072_1_2993 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3036 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1431 (nat_lit 1)) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2849 H c B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 661572)) (ec27162_8072_1_3024 H c B)

omit g in
theorem ec27162_8072_1_3037 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1431 (nat_lit 1)) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2846 H c B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 661572)) (ec27162_8072_1_3024 H c B)

omit g in
theorem ec27162_8072_1_3038 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (ec27162_8072_1_933 H B) ec27162_8072_1_1676 → @Eq.{1} Real (ec27162_8072_1_1537 H B) (ec27162_8072_1_933 H B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1505 ec27162_8072_1_1676) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2855 H c B (ec27162_8072_1_1537 H B) (ec27162_8072_1_933 H B) ec27162_8072_1_1505 ec27162_8072_1_1676 (ec27162_8072_1_3023 H c B)

omit g in
theorem ec27162_8072_1_3039 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) ec27162_8072_1_277 ec27162_8072_1_1867 → @LE.le.{0} Real Real.instLE ec27162_8072_1_1200 ec27162_8072_1_277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1618 ec27162_8072_1_1867) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2858 H c B ec27162_8072_1_1200 ec27162_8072_1_277 ec27162_8072_1_1618 ec27162_8072_1_1867 (ec27162_8072_1_3027 H c B)

omit g in
theorem ec27162_8072_1_3048 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec27162_8072_1_276)) (Nat.mul (nat_lit 69) ec27162_8072_1_1462) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2859 H c B ec27162_8072_1_276 ec27162_8072_1_1462 (nat_lit 69) (ec27162_8072_1_3037 H c B)

omit g in
theorem ec27162_8072_1_3054 :
    ∀ (H c B : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add (nat_lit 0) ec27162_8072_1_1472) Bool.true :=
  fun (H c B : Real) ↦ ec27162_8072_1_2854 H c B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 (nat_lit 0) ec27162_8072_1_1472 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_2847 H c B)) (ec27162_8072_1_3036 H c B)

omit g in
theorem ec27162_8072_1_3055 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add (nat_lit 0) ec27162_8072_1_1472) Bool.true :=
  fun (H c B : Real) ↦ ec27162_8072_1_3054 H c B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec27162_8072_1_3057 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) ec27162_8072_1_1206 ec27162_8072_1_1629 → @LT.lt.{0} Real Real.instLT ec27162_8072_1_425 ec27162_8072_1_1206 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1517 ec27162_8072_1_1629) Bool.true :=
  fun (H c B : Real) ↦ ec27162_8072_1_2854 H c B ec27162_8072_1_425 ec27162_8072_1_1206 ec27162_8072_1_1517 ec27162_8072_1_1629 (ec27162_8072_1_3048 H c B)

omit g in
theorem ec27162_8072_1_3066 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 20492)) ec27162_8072_1_1524) Bool.true :=
  fun (H c B : Real) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_1524 Bool.true (nat_lit 20492) (ec27162_8072_1_3055 H c B)

omit g in
theorem ec27162_8072_1_3070 :
    ∀ (H c B : Real), @Eq.{1} Real ec27162_8072_1_137 ec27162_8072_1_1179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1557 ec27162_8072_1_2026) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3029 H c B (ec27162_8072_1_2849 H c B ec27162_8072_1_1340 ec27162_8072_1_137 (ec27162_8072_1_2802 H c B) (ec27162_8072_1_2941 H c B))

omit g in
theorem ec27162_8072_1_3071 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1557 ec27162_8072_1_2026) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3070 H c B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit g in
theorem ec27162_8072_1_3074 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2222 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1583 ec27162_8072_1_2222) (Bool.or Bool.true Bool.true) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_1583 ec27162_8072_1_2222 Bool.true Bool.true (ec27162_8072_1_3066 H c B)

omit g in
theorem ec27162_8072_1_3082 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 12799)) ec27162_8072_1_2372) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2372 Bool.false (nat_lit 12799) (ec27162_8072_1_3071 H c B)

omit g in
theorem ec27162_8072_1_3119 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1556 H B) ec27162_8072_1_137) (Nat.add ec27162_8072_1_2203 ec27162_8072_1_2220) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3014 A D κ H c B S (ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1506 ec27162_8072_1_137 (ec27162_8072_1_2909 A D κ H c B S) (ec27162_8072_1_2978 A D κ H c B S))

omit g in
theorem ec27162_8072_1_3126 :
    ∀ (H c B : Real), @LE.le.{0} Real Real.instLE ec27162_8072_1_1200 ec27162_8072_1_277 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1618 ec27162_8072_1_1867) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3039 H c B (ec27162_8072_1_2852 H c B ec27162_8072_1_147 ec27162_8072_1_1812 (nat_lit 256) (ec27162_8072_1_2849 H c B ec27162_8072_1_1132 ec27162_8072_1_147 (ec27162_8072_1_2689 H B) (ec27162_8072_1_2979 H c B)))

omit g in
theorem ec27162_8072_1_3127 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1618 ec27162_8072_1_1867) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3126 H c B ec27162_8072_1_797

omit g in
theorem ec27162_8072_1_3134 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 49)) ec27162_8072_1_2331) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2331 Bool.false (nat_lit 49) (ec27162_8072_1_3127 H c B)

omit g in
theorem ec27162_8072_1_3146 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2487 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2340 ec27162_8072_1_2487) (Bool.or Bool.false Bool.true) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2340 ec27162_8072_1_2487 Bool.false Bool.true (ec27162_8072_1_3134 H c B)

omit g in
theorem ec27162_8072_1_3151 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_2036 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1207) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1207 (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2834 A D κ H c B S) (ec27162_8072_1_3123 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3152 :
    ∀ (H c B : Real), @Eq.{1} Real (ec27162_8072_1_263 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_109 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1617 ec27162_8072_1_1651) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3012 H c B (ec27162_8072_1_2846 H c B ec27162_8072_1_518 (ec27162_8072_1_109 B) (ec27162_8072_1_2326 H B) (ec27162_8072_1_2992 H c B))

omit g in
theorem ec27162_8072_1_3153 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1617 ec27162_8072_1_1651) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3152 H c B (ec27162_8072_1_42 B).1

omit g in
theorem ec27162_8072_1_3156 :
    ∀ (H c B : Real), @Eq.{1} Real (ec27162_8072_1_1537 H B) (ec27162_8072_1_933 H B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1505 ec27162_8072_1_1676) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3038 H c B (ec27162_8072_1_2849 H c B ec27162_8072_1_691 (ec27162_8072_1_933 H B) (ec27162_8072_1_2418 H B) (ec27162_8072_1_2991 H c B))

omit g in
theorem ec27162_8072_1_3157 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2261) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2261 Bool.false (nat_lit 6399) (ec27162_8072_1_3153 H c B)

omit g in
theorem ec27162_8072_1_3161 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2505 ec27162_8072_1_2387) (Bool.or Bool.false Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2505 ec27162_8072_1_2387 Bool.false Bool.false (ec27162_8072_1_2853 H c B ec27162_8072_1_2496 Bool.false (nat_lit 6399) (ec27162_8072_1_2857 H c B (ec27162_8072_1_138 c) (ec27162_8072_1_253 c) ec27162_8072_1_2040 ec27162_8072_1_2005 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_8072_1_2847 H c B) (ec27162_8072_1_7 c) ec27162_8072_1_2040 (ec27162_8072_1_2849 H c B ec27162_8072_1_1387 (ec27162_8072_1_7 c) (ec27162_8072_1_2827 H c B) (ec27162_8072_1_2845 H c B))) (ec27162_8072_1_2849 H c B ec27162_8072_1_1290 (ec27162_8072_1_253 c) (ec27162_8072_1_2782 H c B) (ec27162_8072_1_2957 H c B)) (ec27162_8072_1_126 c))) (ec27162_8072_1_3082 H c B)

omit g in
theorem ec27162_8072_1_3162 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2271 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2294 ec27162_8072_1_2271) (Bool.or Bool.false Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2294 ec27162_8072_1_2271 Bool.false Bool.false (ec27162_8072_1_3157 H c B)

omit g in
theorem ec27162_8072_1_3163 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1505 ec27162_8072_1_1676) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3156 H c B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec27162_8072_1_1486 H B) (ec27162_8072_1_765 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist H (ec27162_8072_1_1079 B) (ec27162_8072_1_130 B) (ec27162_8072_1_1486 H B) (ec27162_8072_1_765 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec27162_8072_1_398 H (ec27162_8072_1_1079 B)) (ec27162_8072_1_1486 H B) (ec27162_8072_1_1542 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge H (ec27162_8072_1_1079 B) (ec27162_8072_1_939 H) (ec27162_8072_1_1356 B) (ec27162_8072_1_1542 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H) (ec27162_8072_1_1107 B) (ec27162_8072_1_407 H (ec27162_8072_1_1356 B) (ec27162_8072_1_1356 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec27162_8072_1_1356 B)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec27162_8072_1_1079 B) H (ec27162_8072_1_1356 B) (ec27162_8072_1_939 H) (ec27162_8072_1_1542 H B) (ec27162_8072_1_1107 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single H) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR H (ec27162_8072_1_1356 B) ec27162_8072_1_276 (ec27162_8072_1_1356 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec27162_8072_1_1356 B))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec27162_8072_1_765 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec27162_8072_1_1079 B) (ec27162_8072_1_130 B) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec27162_8072_1_276 (ec27162_8072_1_130 B) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one))))

omit g in
theorem ec27162_8072_1_3165 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_2096 H B) ec27162_8072_1_2085 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2096 H B)) (Nat.add ec27162_8072_1_2066 ec27162_8072_1_2085) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2923 A D κ H c B S (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2096 H B) ec27162_8072_1_2066 ec27162_8072_1_2085 (ec27162_8072_1_3149 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3170 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2236) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2236 Bool.false (nat_lit 6399) (ec27162_8072_1_3163 H c B)

omit g in
theorem ec27162_8072_1_3172 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2702 ec27162_8072_1_2626) (Bool.or Bool.false Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2702 ec27162_8072_1_2626 Bool.false Bool.false (ec27162_8072_1_3161 H c B)

omit g in
theorem ec27162_8072_1_3179 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_789 H c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_1153) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1153 (ec27162_8072_1_789 H c) (ec27162_8072_1_2723 A D κ H c B S) (ec27162_8072_1_3169 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3183 :
    ∀ (H c B : Real), @LT.lt.{0} Real Real.instLT ec27162_8072_1_425 ec27162_8072_1_1206 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1517 ec27162_8072_1_1629) Bool.true :=
  fun (H c B : Real) ↦ ec27162_8072_1_3057 H c B (ec27162_8072_1_3026 H c B)

omit g in
theorem ec27162_8072_1_3184 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1517 ec27162_8072_1_1629) Bool.true :=
  fun (H c B : Real) ↦ ec27162_8072_1_3183 H c B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit g in
theorem ec27162_8072_1_3187 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_376 ec27162_8072_1_1701 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_789 H c) ec27162_8072_1_376) (Nat.add ec27162_8072_1_2018 ec27162_8072_1_1701) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2923 A D κ H c B S (ec27162_8072_1_789 H c) ec27162_8072_1_376 ec27162_8072_1_2018 ec27162_8072_1_1701 (ec27162_8072_1_3178 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3189 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_945 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1067) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1067 (ec27162_8072_1_945 H c) (ec27162_8072_1_2687 A D κ H c B S) (ec27162_8072_1_3177 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3193 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 296)) ec27162_8072_1_2198) Bool.true :=
  fun (H c B : Real) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2198 Bool.true (nat_lit 296) (ec27162_8072_1_3184 H c B)

omit g in
theorem ec27162_8072_1_3199 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_153 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_1002) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1002 (ec27162_8072_1_153 B) (ec27162_8072_1_2666 A D κ H c B S) (ec27162_8072_1_3191 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3209 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (ec27162_8072_1_1343 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647 ec27162_8072_1_897) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_897 (ec27162_8072_1_1343 B) (ec27162_8072_1_2588 A D κ H c B S) (ec27162_8072_1_3201 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3221 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_697) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_697 c (ec27162_8072_1_2556 A D κ H c B S) (ec27162_8072_1_3211 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3232 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_376 ec27162_8072_1_1701 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add c ec27162_8072_1_376) (Nat.add ec27162_8072_1_1876 ec27162_8072_1_1701) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2923 A D κ H c B S c ec27162_8072_1_376 ec27162_8072_1_1876 ec27162_8072_1_1701 (ec27162_8072_1_3222 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3236 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_1493) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_535) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_535 ec27162_8072_1_1493 (ec27162_8072_1_2338 A D κ H c B S) (ec27162_8072_1_3223 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3241 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_366) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_366 B (ec27162_8072_1_2296 A D κ H c S) (ec27162_8072_1_3233 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3248 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_1671 A D κ H c S)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_174) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_174 (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_1503 (ec27162_8072_1_3240 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3255 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3221224979734946254848) ec27162_8072_1_1647 (ec27162_8072_1_2913 A D κ H c B S)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_1179) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1647 ec27162_8072_1_76) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_76 ec27162_8072_1_1179 ec27162_8072_1_688 (ec27162_8072_1_3249 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3258 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_376 ec27162_8072_1_1701 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_376) (Nat.add ec27162_8072_1_1747 ec27162_8072_1_1701) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2923 A D κ H c B S (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_376 ec27162_8072_1_1747 ec27162_8072_1_1701 (ec27162_8072_1_3250 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3268 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec27162_8072_1_276) (Nat.mul (nat_lit 1048576) ec27162_8072_1_1681) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2935 A D κ H c B S (nat_lit 1048576) (ec27162_8072_1_3263 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3270 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec27162_8072_1_276) (Nat.mul (nat_lit 70) ec27162_8072_1_1681) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2935 A D κ H c B S (nat_lit 70) (ec27162_8072_1_3263 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3272 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add (nat_lit 0) ec27162_8072_1_1681) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2929 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 (nat_lit 0) ec27162_8072_1_1681 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_2920 A D κ H c B S)) (ec27162_8072_1_3263 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3273 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add (nat_lit 0) ec27162_8072_1_1681) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3272 A D κ H c B S OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit g in
theorem ec27162_8072_1_3275 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 805306241792939832319)) ec27162_8072_1_1706) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_1706 Bool.true (nat_lit 805306241792939832319) (ec27162_8072_1_3273 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3278 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1583 ec27162_8072_1_2222) (Bool.or Bool.true Bool.true) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3074 H c B (ec27162_8072_1_3193 H c B)

omit g in
theorem ec27162_8072_1_3282 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_2036 A D κ H c S) (ec27162_8072_1_2096 H B)) (Nat.add ec27162_8072_1_2066 ec27162_8072_1_2085) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3165 A D κ H c B S (ec27162_8072_1_3125 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3295 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2294 ec27162_8072_1_2271) (Bool.or Bool.false Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3162 H c B (ec27162_8072_1_3170 H c B)

omit g in
theorem ec27162_8072_1_3315 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2340 ec27162_8072_1_2487) (Bool.or Bool.false Bool.true) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3146 H c B (ec27162_8072_1_3278 H c B)

omit g in
theorem ec27162_8072_1_3317 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2825 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2684 ec27162_8072_1_2825) (Bool.or Bool.true Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2684 ec27162_8072_1_2825 Bool.true Bool.false (ec27162_8072_1_3315 H c B)

omit g in
theorem ec27162_8072_1_3318 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_789 H c) ec27162_8072_1_376) (Nat.add ec27162_8072_1_2018 ec27162_8072_1_1701) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3187 A D κ H c B S (ec27162_8072_1_3268 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3332 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add c ec27162_8072_1_376) (Nat.add ec27162_8072_1_1876 ec27162_8072_1_1701) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3232 A D κ H c B S (ec27162_8072_1_3268 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3334 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2702 ec27162_8072_1_2626) (Bool.or Bool.false Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3172 H c B (ec27162_8072_1_3295 H c B)

omit g in
theorem ec27162_8072_1_3339 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1671 A D κ H c S) ec27162_8072_1_376) (Nat.add ec27162_8072_1_1747 ec27162_8072_1_1701) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3258 A D κ H c B S (ec27162_8072_1_3268 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3386 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2684 ec27162_8072_1_2825) (Bool.or Bool.true Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3317 H c B (ec27162_8072_1_3334 H c B)

omit g in
theorem ec27162_8072_1_3387 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2931 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2885 ec27162_8072_1_2931) (Bool.or Bool.true Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2885 ec27162_8072_1_2931 Bool.true Bool.false (ec27162_8072_1_3386 H c B)

omit g in
theorem ec27162_8072_1_3460 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S

omit g in
theorem ec27162_8072_1_3462 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ n) k) s :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

@[reducible] noncomputable def ec73979_3284_1_1569 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1442 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1570 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1440 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1571 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1443 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1572 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (p : Nat) → Fact (Nat.Prime p) → ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1444 g ι z p hp

@[reducible] noncomputable def ec73979_3284_1_1573 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1445 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1574 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1441 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1575 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1446 g T p hp U

@[reducible] noncomputable def ec73979_3284_1_1576 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_502 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1448 g T p hp F U

@[reducible] noncomputable def ec73979_3284_1_1577 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → Fact (Nat.Prime p) → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → OAI.NumberTheory.ABC.Witt.W.{0} p (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1447 g ι z star p hp

@[reducible] noncomputable def ec73979_3284_1_1578 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1451 g ι z star p hp U

@[reducible] noncomputable def ec73979_3284_1_1579 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → Fact (Nat.Prime p) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h0 : DecidableEq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) ↦ ec73979_3284_1_1449 g ι ec_h0 z star T p

@[reducible] noncomputable def ec73979_3284_1_1580 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (p : Nat) (hp : Fact (Nat.Prime p)) (F : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) ↦ ec73979_3284_1_1450 g ι z star p hp F

@[reducible] noncomputable def ec73979_3284_1_1581 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_506 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1452 g ι z star T p hp U

@[reducible] noncomputable def ec73979_3284_1_1582 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → ι → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → ZMod p :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) (star : ι) (T p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1453 g ι z star T p hp U

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

theorem ec74239_1547_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_63 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_243 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_63 P) → @LT.lt.{0} Real Real.instLT (ec74239_1547_1_243 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_1547_1_63 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_243 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec74239_1547_1_63 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec74239_1547_1_243 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_63 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_243 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_63 P) → @LE.le.{0} Real Real.instLE (ec74239_1547_1_243 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_1547_1_63 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_243 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec74239_1547_1_63 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec74239_1547_1_243 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_63 P) → @LE.le.{0} Real Real.instLE (ec74239_1547_1_63 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec74239_1547_1_243 P) → @LE.le.{0} Real Real.instLE (ec74239_1547_1_243 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_63 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_243 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec74239_1547_1_63 P) (ec74239_1547_1_243 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_63 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec74239_1547_1_243 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec74239_1547_1_63 P) (ec74239_1547_1_243 P)

@[reducible] noncomputable def ec74239_1547_1_307 :
    Nat :=
  ec74239_1547_1_303 (nat_lit 1)

@[reducible] noncomputable def ec74239_1547_1_319 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec74239_1547_1_307

@[reducible] noncomputable def ec74239_1547_1_383 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_213

@[reducible] noncomputable def ec74239_1547_1_394 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_233

@[reducible] noncomputable def ec74239_1547_1_402 :
    Nat :=
  Nat.mul (nat_lit 65536) ec74239_1547_1_394

@[reducible] noncomputable def ec74239_1547_1_436 :
    Nat :=
  ec74239_1547_1_303 ec74239_1547_1_264

@[reducible] noncomputable def ec74239_1547_1_452 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_278

@[reducible] noncomputable def ec74239_1547_1_464 :
    Nat :=
  ec74239_1547_1_300 ec74239_1547_1_287

@[reducible] noncomputable def ec74239_1547_1_504 :
    Nat :=
  Nat.add ec74239_1547_1_319 ec74239_1547_1_383

@[reducible] noncomputable def ec74239_1547_1_511 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49257369305087874)) ec74239_1547_1_504

@[reducible] noncomputable def ec74239_1547_1_557 :
    Nat :=
  Nat.add ec74239_1547_1_452 ec74239_1547_1_464

@[reducible] noncomputable def ec74239_1547_1_584 :
    Nat :=
  Nat.add ec74239_1547_1_436 ec74239_1547_1_557

@[reducible] noncomputable def ec74239_1547_1_586 :
    Nat :=
  ec74239_1547_1_20 ec74239_1547_1_584

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


