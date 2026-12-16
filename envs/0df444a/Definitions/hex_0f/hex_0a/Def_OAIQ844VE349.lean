-- Prove2me | Definitions.hex_0f.hex_0a.Def_OAIQ844VE349
-- name    : OAIQ844VE349
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:56:36.085175+00:00
-- url     : https://prove2.me/theorems/0f0a9269-3d40-5715-afa9-ce36c4921624
-- title:
--   Definitions bundle OAIQ844VE349 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 167 declarations of OpenAI's Lean: 114 definitions and 53 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1668`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1694`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1710`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1745`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1746`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1780`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1820`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1869`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1913`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1959`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1962`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2002`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2025`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2072`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2098`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2185`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2186`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2199`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2202`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2205`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2258`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2260`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2328`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2339`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2353`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2378`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2379`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2382`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2392`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2414`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2422`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2434`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2438`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2439`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2444` and 74 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE328`, `OAIQ844VE335`, `OAIQ844VE336`, `OAIQ844VE337`, `OAIQ844VE338` and `OAIQ844VE341` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE359`, `OAIQ844VE360`, `OAIQ844VE361`, `OAIQ844VE362` and `OAIQ844VE363`.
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
import Definitions.hex_85.hex_7c.Def_OAIQ844VE328
import Definitions.hex_09.hex_77.Def_OAIQ844VE335
import Definitions.hex_9b.hex_55.Def_OAIQ844VE336
import Definitions.hex_a7.hex_8f.Def_OAIQ844VE337
import Definitions.hex_4f.hex_d0.Def_OAIQ844VE338
import Definitions.hex_b0.hex_20.Def_OAIQ844VE341

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
@[reducible] noncomputable def ec27162_8072_1_1668 :
    Nat :=
  ec27162_8072_1_1664 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1694 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_8072_1_1668

omit g in
@[reducible] noncomputable def ec27162_8072_1_1710 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_76

omit g in
@[reducible] noncomputable def ec27162_8072_1_1745 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_174

omit g in
@[reducible] noncomputable def ec27162_8072_1_1746 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1710

omit g in
@[reducible] noncomputable def ec27162_8072_1_1780 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_366

omit g in
@[reducible] noncomputable def ec27162_8072_1_1820 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_535

omit g in
@[reducible] noncomputable def ec27162_8072_1_1869 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_697

omit g in
@[reducible] noncomputable def ec27162_8072_1_1913 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_897

omit g in
@[reducible] noncomputable def ec27162_8072_1_1959 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1002

omit g in
@[reducible] noncomputable def ec27162_8072_1_1962 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1913

omit g in
@[reducible] noncomputable def ec27162_8072_1_2002 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1067

omit g in
@[reducible] noncomputable def ec27162_8072_1_2025 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1153

omit g in
@[reducible] noncomputable def ec27162_8072_1_2072 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1207

omit g in
@[reducible] noncomputable def ec27162_8072_1_2098 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1252

omit g in
@[reducible] noncomputable def ec27162_8072_1_2119 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1326

omit g in
@[reducible] noncomputable def ec27162_8072_1_2173 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1379

omit g in
@[reducible] noncomputable def ec27162_8072_1_2185 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1414

omit g in
@[reducible] noncomputable def ec27162_8072_1_2186 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1414

omit g in
@[reducible] noncomputable def ec27162_8072_1_2199 :
    Nat :=
  Nat.mul (nat_lit 3) ec27162_8072_1_2185

omit g in
@[reducible] noncomputable def ec27162_8072_1_2202 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_8072_1_2186

omit g in
@[reducible] noncomputable def ec27162_8072_1_2205 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1471

omit g in
@[reducible] noncomputable def ec27162_8072_1_2216 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1506

omit g in
@[reducible] noncomputable def ec27162_8072_1_2238 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1580

omit g in
@[reducible] noncomputable def ec27162_8072_1_2258 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_8072_1_2238

omit g in
@[reducible] noncomputable def ec27162_8072_1_2260 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1628

omit g in
@[reducible] noncomputable def ec27162_8072_1_2328 :
    Nat :=
  Nat.add ec27162_8072_1_1746 ec27162_8072_1_1713

omit g in
@[reducible] noncomputable def ec27162_8072_1_2339 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec27162_8072_1_2328

omit g in
@[reducible] noncomputable def ec27162_8072_1_2351 :
    Nat :=
  Nat.add ec27162_8072_1_1694 ec27162_8072_1_1813

omit g in
@[reducible] noncomputable def ec27162_8072_1_2353 :
    Nat :=
  Nat.add ec27162_8072_1_1745 ec27162_8072_1_1781

omit g in
@[reducible] noncomputable def ec27162_8072_1_2378 :
    Nat :=
  ec27162_8072_1_50 ec27162_8072_1_2353

omit g in
@[reducible] noncomputable def ec27162_8072_1_2379 :
    Nat :=
  ec27162_8072_1_37 ec27162_8072_1_2351

omit g in
@[reducible] noncomputable def ec27162_8072_1_2382 :
    Nat :=
  Nat.add ec27162_8072_1_1820 ec27162_8072_1_1781

omit g in
@[reducible] noncomputable def ec27162_8072_1_2392 :
    Nat :=
  ec27162_8072_1_37 ec27162_8072_1_2382

omit g in
@[reducible] noncomputable def ec27162_8072_1_2414 :
    Nat :=
  Nat.add ec27162_8072_1_1962 ec27162_8072_1_1781

omit g in
@[reducible] noncomputable def ec27162_8072_1_2422 :
    Nat :=
  Nat.add ec27162_8072_1_1780 ec27162_8072_1_1977

omit g in
@[reducible] noncomputable def ec27162_8072_1_2434 :
    Nat :=
  Nat.add ec27162_8072_1_1869 ec27162_8072_1_1919

omit g in
@[reducible] noncomputable def ec27162_8072_1_2438 :
    Nat :=
  ec27162_8072_1_103 ec27162_8072_1_2422

omit g in
@[reducible] noncomputable def ec27162_8072_1_2439 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12287)) ec27162_8072_1_2414

omit g in
@[reducible] noncomputable def ec27162_8072_1_2444 :
    Nat :=
  ec27162_8072_1_81 ec27162_8072_1_2434

omit g in
@[reducible] noncomputable def ec27162_8072_1_2491 :
    Nat :=
  Nat.add ec27162_8072_1_2025 ec27162_8072_1_2002

omit g in
@[reducible] noncomputable def ec27162_8072_1_2500 :
    Nat :=
  ec27162_8072_1_59 ec27162_8072_1_2491

omit g in
@[reducible] noncomputable def ec27162_8072_1_2502 :
    Nat :=
  Nat.add ec27162_8072_1_2216 ec27162_8072_1_1709

omit g in
@[reducible] noncomputable def ec27162_8072_1_2512 :
    Nat :=
  ec27162_8072_1_59 ec27162_8072_1_2502

omit g in
@[reducible] noncomputable def ec27162_8072_1_2514 :
    Nat :=
  Nat.add ec27162_8072_1_1959 ec27162_8072_1_2122

omit g in
@[reducible] noncomputable def ec27162_8072_1_2530 :
    Nat :=
  ec27162_8072_1_103 ec27162_8072_1_2514

omit g in
@[reducible] noncomputable def ec27162_8072_1_2561 :
    Nat :=
  Nat.add ec27162_8072_1_2072 ec27162_8072_1_2199

omit g in
@[reducible] noncomputable def ec27162_8072_1_2562 :
    Nat :=
  Nat.add ec27162_8072_1_2119 ec27162_8072_1_2173

omit g in
@[reducible] noncomputable def ec27162_8072_1_2565 :
    Nat :=
  ec27162_8072_1_59 ec27162_8072_1_2561

omit g in
@[reducible] noncomputable def ec27162_8072_1_2580 :
    Nat :=
  Nat.add ec27162_8072_1_2378 ec27162_8072_1_1762

omit g in
@[reducible] noncomputable def ec27162_8072_1_2602 :
    Nat :=
  Nat.add ec27162_8072_1_2205 ec27162_8072_1_2262

omit g in
@[reducible] noncomputable def ec27162_8072_1_2613 :
    Nat :=
  ec27162_8072_1_59 ec27162_8072_1_2602

omit g in
@[reducible] noncomputable def ec27162_8072_1_2632 :
    Nat :=
  Nat.add ec27162_8072_1_2202 ec27162_8072_1_2330

omit g in
@[reducible] noncomputable def ec27162_8072_1_2637 :
    Nat :=
  ec27162_8072_1_50 ec27162_8072_1_2632

omit g in
@[reducible] noncomputable def ec27162_8072_1_2651 :
    Nat :=
  Nat.add ec27162_8072_1_2258 ec27162_8072_1_2374

omit g in
@[reducible] noncomputable def ec27162_8072_1_2654 :
    Nat :=
  ec27162_8072_1_81 ec27162_8072_1_2651

omit g in
@[reducible] noncomputable def ec27162_8072_1_2678 :
    Nat :=
  Nat.add ec27162_8072_1_2379 ec27162_8072_1_2439

omit g in
@[reducible] noncomputable def ec27162_8072_1_2682 :
    Nat :=
  Nat.add ec27162_8072_1_2562 ec27162_8072_1_2109

omit g in
@[reducible] noncomputable def ec27162_8072_1_2685 :
    Nat :=
  ec27162_8072_1_103 ec27162_8072_1_2682

omit g in
@[reducible] noncomputable def ec27162_8072_1_2686 :
    Nat :=
  Nat.add ec27162_8072_1_2392 ec27162_8072_1_2444

omit g in
@[reducible] noncomputable def ec27162_8072_1_2692 :
    Nat :=
  Nat.add ec27162_8072_1_2098 ec27162_8072_1_2593

omit g in
@[reducible] noncomputable def ec27162_8072_1_2695 :
    Nat :=
  ec27162_8072_1_59 ec27162_8072_1_2692

omit g in
@[reducible] noncomputable def ec27162_8072_1_2744 :
    Nat :=
  Nat.add ec27162_8072_1_2500 ec27162_8072_1_2565

omit g in
@[reducible] noncomputable def ec27162_8072_1_2769 :
    Nat :=
  Nat.add ec27162_8072_1_2339 ec27162_8072_1_2686

omit g in
@[reducible] noncomputable def ec27162_8072_1_2772 :
    Nat :=
  Nat.add ec27162_8072_1_2595 ec27162_8072_1_2613

omit g in
@[reducible] noncomputable def ec27162_8072_1_2795 :
    Nat :=
  Nat.add ec27162_8072_1_2637 ec27162_8072_1_2654

omit g in
@[reducible] noncomputable def ec27162_8072_1_2819 :
    Nat :=
  Nat.add ec27162_8072_1_2438 ec27162_8072_1_2744

omit g in
@[reducible] noncomputable def ec27162_8072_1_2841 :
    Nat :=
  Nat.add ec27162_8072_1_2580 ec27162_8072_1_2769

omit g in
@[reducible] noncomputable def ec27162_8072_1_2878 :
    Nat :=
  Nat.add ec27162_8072_1_2695 ec27162_8072_1_2795

omit g in
@[reducible] noncomputable def ec27162_8072_1_2881 :
    Nat :=
  Nat.add ec27162_8072_1_2678 ec27162_8072_1_2819

omit g in
@[reducible] noncomputable def ec27162_8072_1_2915 :
    Nat :=
  Nat.add ec27162_8072_1_2841 ec27162_8072_1_2881

omit g in
theorem ec27162_8072_1_2939 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_1723 B (Nat.add ec27162_8072_1_942 ec27162_8072_1_1118) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (nat_lit 0) ec27162_8072_1_326 (ec27162_8072_1_1756 B) (ec27162_8072_1_2646 B) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_1757 B ec27162_8072_1_942 ec27162_8072_1_1118 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_1726 B) ec27162_8072_1_607 Bool.true (nat_lit 99) (ec27162_8072_1_1761 B (ec27162_8072_1_1343 B) (nat_lit 0) ec27162_8072_1_497 (ec27162_8072_1_1754 B) (ec27162_8072_1_2524 B) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c (ec27162_8072_1_1343 B) (ec27162_8072_1_1147 A D κ H c B K g) (ec27162_8072_1_483 A D κ H c B K g)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_1726 B) (ec27162_8072_1_1400 B) B ec27162_8072_1_672 ec27162_8072_1_346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_1726 B) (ec27162_8072_1_1343 B) ec27162_8072_1_515 (nat_lit 100) (ec27162_8072_1_2523 B)) (ec27162_8072_1_2647 B) (ec27162_8072_1_2289 B)))

omit g in
theorem ec27162_8072_1_3001 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) ec27162_8072_1_151 ec27162_8072_1_1752 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_109 B) ec27162_8072_1_151) (Nat.add ec27162_8072_1_1648 ec27162_8072_1_1752) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2856 H c B (ec27162_8072_1_109 B) ec27162_8072_1_151 ec27162_8072_1_1648 ec27162_8072_1_1752 (ec27162_8072_1_2849 H c B ec27162_8072_1_518 (ec27162_8072_1_109 B) (ec27162_8072_1_2326 H B) (ec27162_8072_1_2992 H c B))

omit g in
theorem ec27162_8072_1_3003 :
    ∀ (H c B : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_7 c) (ec27162_8072_1_1410 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2048 ec27162_8072_1_1698) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2858 H c B (ec27162_8072_1_7 c) (ec27162_8072_1_1410 B) ec27162_8072_1_2048 ec27162_8072_1_1698 (ec27162_8072_1_2846 H c B ec27162_8072_1_1387 (ec27162_8072_1_7 c) (ec27162_8072_1_2827 H c B) (ec27162_8072_1_2845 H c B)) (ec27162_8072_1_2849 H c B ec27162_8072_1_845 (ec27162_8072_1_1410 B) (ec27162_8072_1_2535 H B) (ec27162_8072_1_2990 H c B))

omit g in
theorem ec27162_8072_1_3004 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2048 ec27162_8072_1_1698) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3003 H c B (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false c (ec27162_8072_1_1343 B) (ec27162_8072_1_483 A D κ H c B K g) (ec27162_8072_1_1147 A D κ H c B K g))

omit g in
theorem ec27162_8072_1_3016 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_1486 H B) ec27162_8072_1_2262 → @Eq.{1} Real (ec27162_8072_1_1556 H B) (ec27162_8072_1_1486 H B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2205 ec27162_8072_1_2262) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2930 A D κ H c B S (ec27162_8072_1_1556 H B) (ec27162_8072_1_1486 H B) ec27162_8072_1_2205 ec27162_8072_1_2262 (ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1471 (ec27162_8072_1_1556 H B) (ec27162_8072_1_2905 A D κ H c B S) (ec27162_8072_1_2988 A D κ H c B S))

omit g in
theorem ec27162_8072_1_3020 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2433) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2433 Bool.false (nat_lit 6399) (ec27162_8072_1_3004 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3060 :
    ∀ (H c B : Real), @Eq.{1} Real ec27162_8072_1_144 ec27162_8072_1_247 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1862 ec27162_8072_1_1860) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2857 H c B ec27162_8072_1_247 ec27162_8072_1_144 ec27162_8072_1_1862 ec27162_8072_1_1860 (ec27162_8072_1_2859 H c B ec27162_8072_1_147 ec27162_8072_1_1811 (nat_lit 2) (ec27162_8072_1_2846 H c B ec27162_8072_1_1132 ec27162_8072_1_147 (ec27162_8072_1_2689 H B) (ec27162_8072_1_2979 H c B))) (ec27162_8072_1_2849 H c B ec27162_8072_1_1174 ec27162_8072_1_144 (ec27162_8072_1_2719 H B) (ec27162_8072_1_2975 H c B))

omit g in
theorem ec27162_8072_1_3061 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1862 ec27162_8072_1_1860) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3060 H c B ec27162_8072_1_431

omit g in
theorem ec27162_8072_1_3067 :
    ∀ (H c B : Real), @Eq.{1} Real (ec27162_8072_1_946 H c) (ec27162_8072_1_572 H c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2480 ec27162_8072_1_1928) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2857 H c B (ec27162_8072_1_572 H c) (ec27162_8072_1_946 H c) ec27162_8072_1_2480 ec27162_8072_1_1928 (ec27162_8072_1_2850 H c B (ec27162_8072_1_108 H) (ec27162_8072_1_253 c) ec27162_8072_1_1974 ec27162_8072_1_2009 (ec27162_8072_1_2846 H c B ec27162_8072_1_1263 (ec27162_8072_1_108 H) (ec27162_8072_1_2764 H c B) (ec27162_8072_1_2967 H c B)) (ec27162_8072_1_2846 H c B ec27162_8072_1_1290 (ec27162_8072_1_253 c) (ec27162_8072_1_2782 H c B) (ec27162_8072_1_2957 H c B))) (ec27162_8072_1_2849 H c B ec27162_8072_1_1211 (ec27162_8072_1_946 H c) (ec27162_8072_1_2745 H B) (ec27162_8072_1_2971 H c B))

omit g in
theorem ec27162_8072_1_3068 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2480 ec27162_8072_1_1928) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3067 H c B (ec27162_8072_1_2247 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3069 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2415) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2415 Bool.false (nat_lit 6399) (ec27162_8072_1_3061 H c B)

omit g in
theorem ec27162_8072_1_3077 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2635) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2635 Bool.false (nat_lit 6399) (ec27162_8072_1_3068 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3079 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_8072_1_1556 H B) (ec27162_8072_1_1486 H B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2205 ec27162_8072_1_2262) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3016 A D κ H c B S (ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1628 (ec27162_8072_1_1486 H B) (ec27162_8072_1_2912 A D κ H c B S) (ec27162_8072_1_2916 A D κ H c B S))

omit g in
theorem ec27162_8072_1_3080 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2205 ec27162_8072_1_2262) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3079 A D κ H c B S (ec27162_8072_1_1531 H B).2

omit g in
theorem ec27162_8072_1_3083 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2443 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2440 ec27162_8072_1_2443) (Bool.or Bool.false Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2440 ec27162_8072_1_2443 Bool.false Bool.false (ec27162_8072_1_3069 H c B)

omit g in
theorem ec27162_8072_1_3094 :
    ∀ (H c B : Real), @Eq.{1} Real ec27162_8072_1_151 ec27162_8072_1_203 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1753 ec27162_8072_1_1777) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2855 H c B ec27162_8072_1_151 ec27162_8072_1_203 ec27162_8072_1_1753 ec27162_8072_1_1777 (ec27162_8072_1_2846 H c B ec27162_8072_1_994 ec27162_8072_1_151 (ec27162_8072_1_2641 H B) (ec27162_8072_1_2984 H c B)) (ec27162_8072_1_2846 H c B ec27162_8072_1_1045 ec27162_8072_1_135 (ec27162_8072_1_2667 H B) (ec27162_8072_1_2982 H c B))

omit g in
theorem ec27162_8072_1_3095 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1753 ec27162_8072_1_1777) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3094 H c B ec27162_8072_1_85

omit g in
theorem ec27162_8072_1_3096 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_8072_1_2602) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2602 Bool.false (nat_lit 1638399) (ec27162_8072_1_3080 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3097 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2357) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2357 Bool.false (nat_lit 6399) (ec27162_8072_1_3095 H c B)

omit g in
theorem ec27162_8072_1_3104 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2628 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2381 ec27162_8072_1_2628) (Bool.or Bool.false Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2381 ec27162_8072_1_2628 Bool.false Bool.false (ec27162_8072_1_3097 H c B)

omit g in
theorem ec27162_8072_1_3105 :
    ∀ (H c B : Real), @Eq.{1} Real ec27162_8072_1_135 ec27162_8072_1_702 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2473 ec27162_8072_1_1785) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2857 H c B ec27162_8072_1_702 ec27162_8072_1_135 ec27162_8072_1_2473 ec27162_8072_1_1785 (ec27162_8072_1_2850 H c B ec27162_8072_1_281 ec27162_8072_1_144 ec27162_8072_1_2044 ec27162_8072_1_1858 (ec27162_8072_1_2859 H c B ec27162_8072_1_137 ec27162_8072_1_2020 (nat_lit 2) (ec27162_8072_1_2846 H c B ec27162_8072_1_1340 ec27162_8072_1_137 (ec27162_8072_1_2802 H c B) (ec27162_8072_1_2941 H c B))) (ec27162_8072_1_2846 H c B ec27162_8072_1_1174 ec27162_8072_1_144 (ec27162_8072_1_2719 H B) (ec27162_8072_1_2975 H c B))) (ec27162_8072_1_2849 H c B ec27162_8072_1_1045 ec27162_8072_1_135 (ec27162_8072_1_2667 H B) (ec27162_8072_1_2982 H c B))

omit g in
theorem ec27162_8072_1_3106 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2473 ec27162_8072_1_1785) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_3105 H c B ec27162_8072_1_786

omit g in
theorem ec27162_8072_1_3112 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2622) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2622 Bool.false (nat_lit 6399) (ec27162_8072_1_3106 H c B)

omit g in
theorem ec27162_8072_1_3117 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_109 B) ec27162_8072_1_151) (Nat.add ec27162_8072_1_1648 ec27162_8072_1_1752) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3001 H c B (ec27162_8072_1_2849 H c B ec27162_8072_1_994 ec27162_8072_1_151 (ec27162_8072_1_2641 H B) (ec27162_8072_1_2984 H c B))

omit g in
theorem ec27162_8072_1_3159 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real (ec27162_8072_1_253 c) (ec27162_8072_1_138 c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2233 ec27162_8072_1_2165) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2922 A D κ H c B S (ec27162_8072_1_138 c) (ec27162_8072_1_253 c) ec27162_8072_1_2233 ec27162_8072_1_2165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_7 c) ec27162_8072_1_2233 (ec27162_8072_1_2919 A D κ H c B S ec27162_8072_1_1580 (ec27162_8072_1_7 c) (ec27162_8072_1_2910 A D κ H c B S) (ec27162_8072_1_2968 A D κ H c B S))) (ec27162_8072_1_3064 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3160 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2233 ec27162_8072_1_2165) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3159 A D κ H c B S (ec27162_8072_1_126 c)

omit g in
theorem ec27162_8072_1_3174 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 80530636799)) ec27162_8072_1_2586) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2586 Bool.false (nat_lit 80530636799) (ec27162_8072_1_3160 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3181 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2613 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2595 ec27162_8072_1_2613) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2595 ec27162_8072_1_2613 Bool.false Bool.false (ec27162_8072_1_3174 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3197 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2440 ec27162_8072_1_2443) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3083 H c B (ec27162_8072_1_3020 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3198 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1669 ec27162_8072_1_2359) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3186 H c B ((ec27162_8072_1_323 H B).2.2.2.2.2.2.2.2.2.2.1 ((ec27162_8072_1_323 H B).1 (ec27162_8072_1_1605 A D κ H c B K g) ((ec27162_8072_1_42 B).2.1 (ec27162_8072_1_2939 A D κ H c B K g))))

omit g in
theorem ec27162_8072_1_3203 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2560) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2560 Bool.false (nat_lit 6399) (ec27162_8072_1_3198 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3207 :
    ∀ (H c B : Real), @Eq.{1} Real (ec27162_8072_1_1410 B) (ec27162_8072_1_426 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1704 ec27162_8072_1_2318) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2855 H c B (ec27162_8072_1_1410 B) (ec27162_8072_1_426 B) ec27162_8072_1_1704 ec27162_8072_1_2318 (ec27162_8072_1_2846 H c B ec27162_8072_1_845 (ec27162_8072_1_1410 B) (ec27162_8072_1_2535 H B) (ec27162_8072_1_2990 H c B)) (ec27162_8072_1_3117 H c B)

omit g in
theorem ec27162_8072_1_3208 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (ec27162_8072_1_108 H) ec27162_8072_1_2122 → @LE.le.{0} Real Real.instLE (ec27162_8072_1_153 B) (ec27162_8072_1_108 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1959 ec27162_8072_1_2122) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2926 A D κ H c B S (ec27162_8072_1_153 B) (ec27162_8072_1_108 H) ec27162_8072_1_1959 ec27162_8072_1_2122 (ec27162_8072_1_3200 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3212 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2547 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2566 ec27162_8072_1_2547) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2566 ec27162_8072_1_2547 Bool.false Bool.false (ec27162_8072_1_3203 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3216 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1704 ec27162_8072_1_2318) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3207 H c B (ec27162_8072_1_2312 B (ec27162_8072_1_2939 A D κ H c B K g))

omit g in
theorem ec27162_8072_1_3226 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ (nat_lit 6399)) ec27162_8072_1_2549) Bool.false :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2853 H c B ec27162_8072_1_2549 Bool.false (nat_lit 6399) (ec27162_8072_1_3216 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3237 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2638 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2552 ec27162_8072_1_2638) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2552 ec27162_8072_1_2638 Bool.false Bool.false (ec27162_8072_1_3226 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3260 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2381 ec27162_8072_1_2628) (Bool.or Bool.false Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3104 H c B (ec27162_8072_1_3112 H c B)

omit g in
theorem ec27162_8072_1_3266 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2691 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2746 ec27162_8072_1_2691) (Bool.or Bool.false Bool.false) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2746 ec27162_8072_1_2691 Bool.false Bool.false (ec27162_8072_1_3260 H c B)

omit g in
theorem ec27162_8072_1_3279 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2595 ec27162_8072_1_2613) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3181 A D κ H c B S (ec27162_8072_1_3096 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3286 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @Eq.{1} Real ec27162_8072_1_137 ec27162_8072_1_1179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2216 ec27162_8072_1_1709) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2930 A D κ H c B S ec27162_8072_1_137 ec27162_8072_1_1179 ec27162_8072_1_2216 ec27162_8072_1_1709 (ec27162_8072_1_2918 A D κ H c B S ec27162_8072_1_1506 ec27162_8072_1_137 (ec27162_8072_1_2909 A D κ H c B S) (ec27162_8072_1_2978 A D κ H c B S)) (ec27162_8072_1_3254 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3287 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2216 ec27162_8072_1_1709) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3286 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit g in
theorem ec27162_8072_1_3288 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LE.le.{0} Real Real.instLE (ec27162_8072_1_153 B) (ec27162_8072_1_108 H) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1959 ec27162_8072_1_2122) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3208 A D κ H c B S (ec27162_8072_1_3089 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3289 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1959 ec27162_8072_1_2122) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3288 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (Real.exp B) H (ec27162_8072_1_1441 A D κ H c B K g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false B).1)

omit g in
theorem ec27162_8072_1_3291 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1638399)) ec27162_8072_1_2502) Bool.false :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2502 Bool.false (nat_lit 1638399) (ec27162_8072_1_3287 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3293 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 80530636799)) ec27162_8072_1_2514) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2514 Bool.false (nat_lit 80530636799) (ec27162_8072_1_3289 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3296 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2552 ec27162_8072_1_2638) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3237 A D κ H c B K g (ec27162_8072_1_3077 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3299 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) ec27162_8072_1_2753 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_2770 ec27162_8072_1_2753) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2851 H c B ec27162_8072_1_2770 ec27162_8072_1_2753 Bool.false Bool.false (ec27162_8072_1_3296 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_3433 :
    ∀ (H B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2729 H B) (Nat.add k l) (Bool.or s t) :=
  fun (H B : Real) ↦ ec27162_8072_1_2733 H B

omit g in
theorem ec27162_8072_1_3439 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11413922895607785104400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11413922895607785104400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11413922895607785104400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_963 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2728 H B

omit g in
theorem ec27162_8072_1_3442 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_350 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2470 H B

omit g in
theorem ec27162_8072_1_3443 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526344) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_335 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2475 H B

omit g in
theorem ec27162_8072_1_3444 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_193 d) :=
  fun (H B : Real) ↦ ec27162_8072_1_2011 H B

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

@[reducible] noncomputable def ec24948_5651_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_251

@[reducible] noncomputable def ec24948_5651_1_272 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_247

@[reducible] noncomputable def ec24948_5651_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_379

@[reducible] noncomputable def ec24948_5651_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_394

@[reducible] noncomputable def ec24948_5651_1_422 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_414

@[reducible] noncomputable def ec24948_5651_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_422

@[reducible] noncomputable def ec24948_5651_1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_435

@[reducible] noncomputable def ec24948_5651_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_450

@[reducible] noncomputable def ec24948_5651_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_452

@[reducible] noncomputable def ec24948_5651_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_470

@[reducible] noncomputable def ec24948_5651_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_475

@[reducible] noncomputable def ec24948_5651_1_498 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_487

@[reducible] noncomputable def ec24948_5651_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_498

@[reducible] noncomputable def ec24948_5651_1_920 :
    Nat :=
  Nat.add ec24948_5651_1_784 ec24948_5651_1_645

@[reducible] noncomputable def ec24948_5651_1_1055 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_876 g T (ec24948_5651_1_1014 g T)

@[reducible] noncomputable def ec24948_5651_1_1056 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_247) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec24948_5651_1_247 (ec24948_5651_1_809 g T) (ec24948_5651_1_1022 g T)

@[reducible] noncomputable def ec24948_5651_1_1058 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_389) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_389 ec24948_5651_1_90 (ec24948_5651_1_1040 g T)

@[reducible] noncomputable def ec24948_5651_1_1061 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec24948_5651_1_272 (ec24948_5651_1_1056 g T)

@[reducible] noncomputable def ec24948_5651_1_1068 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T)

@[reducible] noncomputable def ec24948_5651_1_1081 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_394) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_394 ec24948_5651_1_472 (ec24948_5651_1_1036 g T)

@[reducible] noncomputable def ec24948_5651_1_1084 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_414) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_414 (ec24948_5651_1_361 g) (ec24948_5651_1_1081 g T)

@[reducible] noncomputable def ec24948_5651_1_1085 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_411) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_411 (ec24948_5651_1_471 g) (ec24948_5651_1_1058 g T)

@[reducible] noncomputable def ec24948_5651_1_1088 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_422) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_422 (ec24948_5651_1_79 g) (ec24948_5651_1_1084 g T)

@[reducible] noncomputable def ec24948_5651_1_1089 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_421) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_421 ec24948_5651_1_87 (ec24948_5651_1_1085 g T)

@[reducible] noncomputable def ec24948_5651_1_1092 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_437) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_437 ec24948_5651_1_77 (ec24948_5651_1_1089 g T)

@[reducible] noncomputable def ec24948_5651_1_1093 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_880 g T (ec24948_5651_1_1053 g T)

@[reducible] noncomputable def ec24948_5651_1_1094 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_435) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_435 (ec24948_5651_1_168 g) (ec24948_5651_1_1088 g T)

@[reducible] noncomputable def ec24948_5651_1_1095 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_880 g T (ec24948_5651_1_1055 g T)

@[reducible] noncomputable def ec24948_5651_1_1096 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_445) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_445 ec24948_5651_1_80 (ec24948_5651_1_1092 g T)

@[reducible] noncomputable def ec24948_5651_1_1097 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_450) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_450 ec24948_5651_1_90 (ec24948_5651_1_1094 g T)

@[reducible] noncomputable def ec24948_5651_1_1099 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_452) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_452 ec24948_5651_1_85 (ec24948_5651_1_1097 g T)

@[reducible] noncomputable def ec24948_5651_1_1102 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_470) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_470 ec24948_5651_1_87 (ec24948_5651_1_1099 g T)

@[reducible] noncomputable def ec24948_5651_1_1108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_453) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_453 (ec24948_5651_1_623 g T) (ec24948_5651_1_1096 g T)

@[reducible] noncomputable def ec24948_5651_1_1111 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_475) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_475 (ec24948_5651_1_103 g) (ec24948_5651_1_1102 g T)

@[reducible] noncomputable def ec24948_5651_1_1113 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_463) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_463 (ec24948_5651_1_436 g T) (ec24948_5651_1_1108 g T)

@[reducible] noncomputable def ec24948_5651_1_1114 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_487) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_487 ec24948_5651_1_80 (ec24948_5651_1_1111 g T)

@[reducible] noncomputable def ec24948_5651_1_1116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_498) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_498 ec24948_5651_1_77 (ec24948_5651_1_1114 g T)

@[reducible] noncomputable def ec24948_5651_1_1118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_476) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_476 (ec24948_5651_1_420 g) (ec24948_5651_1_1113 g T)

@[reducible] noncomputable def ec24948_5651_1_1123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48848) ec24948_5651_1_508 (ec24948_5651_1_1116 g T)

@[reducible] noncomputable def ec24948_5651_1_1135 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_489) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_489 (ec24948_5651_1_390 g) (ec24948_5651_1_1118 g T)

@[reducible] noncomputable def ec24948_5651_1_1137 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_496) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_496 (ec24948_5651_1_76 g) (ec24948_5651_1_1135 g T)

@[reducible] noncomputable def ec24948_5651_1_1139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_507) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_507 (ec24948_5651_1_334 g) (ec24948_5651_1_1137 g T)

@[reducible] noncomputable def ec24948_5651_1_1140 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_522) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_522 (ec24948_5651_1_365 g) (ec24948_5651_1_1139 g T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


