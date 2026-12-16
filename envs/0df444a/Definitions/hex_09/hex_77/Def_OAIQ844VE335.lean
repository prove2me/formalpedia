-- Prove2me | Definitions.hex_09.hex_77.Def_OAIQ844VE335
-- name    : OAIQ844VE335
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:39:30.994131+00:00
-- url     : https://prove2.me/theorems/09774e68-d125-5959-99bf-d0d7d5678f38
-- title:
--   Definitions bundle OAIQ844VE335 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 162 declarations of OpenAI's Lean: 133 definitions and 29 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1351`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1360`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1365`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1373`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1419`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1427`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1436`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1437`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1459`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1466`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1484`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1485`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1504`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1510`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1515`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1525`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1529`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1534`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1571`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1575`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1611`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1633`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1644`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1653`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1679`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1682`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1707`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1711`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1740`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1750`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1772`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1774`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1814`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1826`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1833`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1854`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1856`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1903`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1909`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1963` and 93 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE315`, `OAIQ844VE316`, `OAIQ844VE317`, `OAIQ844VE318`, `OAIQ844VE324`, `OAIQ844VE326` and `OAIQ844VE327` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE347`, `OAIQ844VE348`, `OAIQ844VE349`, `OAIQ844VE350`, `OAIQ844VE351` and `OAIQ844VE352`.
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
import Definitions.hex_a1.hex_27.Def_OAIQ844VE315
import Definitions.hex_cc.hex_67.Def_OAIQ844VE316
import Definitions.hex_51.hex_40.Def_OAIQ844VE317
import Definitions.hex_ad.hex_49.Def_OAIQ844VE318
import Definitions.hex_26.hex_80.Def_OAIQ844VE324
import Definitions.hex_3e.hex_11.Def_OAIQ844VE326
import Definitions.hex_04.hex_57.Def_OAIQ844VE327

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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
@[reducible] noncomputable def ec27162_8072_1_1351 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1320

omit g in
@[reducible] noncomputable def ec27162_8072_1_1360 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1320

omit g in
@[reducible] noncomputable def ec27162_8072_1_1365 :
    Nat :=
  ec27162_8072_1_1351 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1373 :
    Nat :=
  ec27162_8072_1_1360 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1419 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_10

omit g in
@[reducible] noncomputable def ec27162_8072_1_1427 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_10

omit g in
@[reducible] noncomputable def ec27162_8072_1_1436 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_8072_1_1365

omit g in
@[reducible] noncomputable def ec27162_8072_1_1437 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_1373

omit g in
@[reducible] noncomputable def ec27162_8072_1_1459 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_191

omit g in
@[reducible] noncomputable def ec27162_8072_1_1466 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_191

omit g in
@[reducible] noncomputable def ec27162_8072_1_1484 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_1427

omit g in
@[reducible] noncomputable def ec27162_8072_1_1485 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 142208)) ec27162_8072_1_1437

omit g in
@[reducible] noncomputable def ec27162_8072_1_1504 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_308

omit g in
@[reducible] noncomputable def ec27162_8072_1_1510 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_308

omit g in
@[reducible] noncomputable def ec27162_8072_1_1515 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1459

omit g in
@[reducible] noncomputable def ec27162_8072_1_1525 :
    Nat :=
  Nat.mul (nat_lit 1) ec27162_8072_1_1459

omit g in
@[reducible] noncomputable def ec27162_8072_1_1529 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_8072_1_1466

omit g in
@[reducible] noncomputable def ec27162_8072_1_1534 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_1484

omit g in
@[reducible] noncomputable def ec27162_8072_1_1571 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_522

omit g in
@[reducible] noncomputable def ec27162_8072_1_1575 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_522

omit g in
@[reducible] noncomputable def ec27162_8072_1_1611 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_698

omit g in
@[reducible] noncomputable def ec27162_8072_1_1633 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_698

omit g in
@[reducible] noncomputable def ec27162_8072_1_1644 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_806

omit g in
@[reducible] noncomputable def ec27162_8072_1_1653 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_806

omit g in
@[reducible] noncomputable def ec27162_8072_1_1679 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_955

omit g in
@[reducible] noncomputable def ec27162_8072_1_1682 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_955

omit g in
@[reducible] noncomputable def ec27162_8072_1_1707 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_1066

omit g in
@[reducible] noncomputable def ec27162_8072_1_1711 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_1066

omit g in
@[reducible] noncomputable def ec27162_8072_1_1740 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_1121

omit g in
@[reducible] noncomputable def ec27162_8072_1_1750 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_1121

omit g in
@[reducible] noncomputable def ec27162_8072_1_1772 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_1176

omit g in
@[reducible] noncomputable def ec27162_8072_1_1774 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_1176

omit g in
@[reducible] noncomputable def ec27162_8072_1_1814 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_1210

omit g in
@[reducible] noncomputable def ec27162_8072_1_1826 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_1210

omit g in
@[reducible] noncomputable def ec27162_8072_1_1833 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_1774

omit g in
@[reducible] noncomputable def ec27162_8072_1_1854 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_1268

omit g in
@[reducible] noncomputable def ec27162_8072_1_1856 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_1268

omit g in
@[reducible] noncomputable def ec27162_8072_1_1903 :
    Nat :=
  ec27162_8072_1_1351 ec27162_8072_1_1284

omit g in
@[reducible] noncomputable def ec27162_8072_1_1909 :
    Nat :=
  ec27162_8072_1_1360 ec27162_8072_1_1284

omit g in
@[reducible] noncomputable def ec27162_8072_1_1963 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_1903

omit g in
@[reducible] noncomputable def ec27162_8072_1_1969 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_1909

omit g in
@[reducible] noncomputable def ec27162_8072_1_2105 :
    Nat :=
  Nat.add ec27162_8072_1_1436 ec27162_8072_1_1515

omit g in
@[reducible] noncomputable def ec27162_8072_1_2139 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2060)) ec27162_8072_1_2105

omit g in
@[reducible] noncomputable def ec27162_8072_1_2161 :
    Nat :=
  Nat.add ec27162_8072_1_1504 ec27162_8072_1_1525

omit g in
@[reducible] noncomputable def ec27162_8072_1_2170 :
    Nat :=
  Nat.add ec27162_8072_1_1485 ec27162_8072_1_1534

omit g in
@[reducible] noncomputable def ec27162_8072_1_2213 :
    Nat :=
  Nat.add ec27162_8072_1_1575 ec27162_8072_1_1611

omit g in
@[reducible] noncomputable def ec27162_8072_1_2219 :
    Nat :=
  Nat.add ec27162_8072_1_1419 ec27162_8072_1_1711

omit g in
@[reducible] noncomputable def ec27162_8072_1_2249 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2219

omit g in
@[reducible] noncomputable def ec27162_8072_1_2259 :
    Nat :=
  Nat.add ec27162_8072_1_1682 ec27162_8072_1_1571

omit g in
@[reducible] noncomputable def ec27162_8072_1_2279 :
    Nat :=
  Nat.add ec27162_8072_1_1466 ec27162_8072_1_1772

omit g in
@[reducible] noncomputable def ec27162_8072_1_2298 :
    Nat :=
  Nat.add ec27162_8072_1_1633 ec27162_8072_1_1707

omit g in
@[reducible] noncomputable def ec27162_8072_1_2306 :
    Nat :=
  ec27162_8072_1_25 ec27162_8072_1_2279

omit g in
@[reducible] noncomputable def ec27162_8072_1_2313 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2298

omit g in
@[reducible] noncomputable def ec27162_8072_1_2320 :
    Nat :=
  Nat.add ec27162_8072_1_1750 ec27162_8072_1_1679

omit g in
@[reducible] noncomputable def ec27162_8072_1_2329 :
    Nat :=
  Nat.add ec27162_8072_1_1529 ec27162_8072_1_1969

omit g in
@[reducible] noncomputable def ec27162_8072_1_2332 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2320

omit g in
@[reducible] noncomputable def ec27162_8072_1_2343 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249)) ec27162_8072_1_2329

omit g in
@[reducible] noncomputable def ec27162_8072_1_2371 :
    Nat :=
  Nat.add ec27162_8072_1_1814 ec27162_8072_1_1740

omit g in
@[reducible] noncomputable def ec27162_8072_1_2385 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2371

omit g in
@[reducible] noncomputable def ec27162_8072_1_2408 :
    Nat :=
  Nat.add ec27162_8072_1_1833 ec27162_8072_1_1856

omit g in
@[reducible] noncomputable def ec27162_8072_1_2441 :
    Nat :=
  Nat.add ec27162_8072_1_1963 ec27162_8072_1_1854

omit g in
@[reducible] noncomputable def ec27162_8072_1_2454 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2441

omit g in
@[reducible] noncomputable def ec27162_8072_1_2463 :
    Nat :=
  Nat.add ec27162_8072_1_1653 ec27162_8072_1_2161

omit g in
@[reducible] noncomputable def ec27162_8072_1_2466 :
    Nat :=
  Nat.add ec27162_8072_1_1510 ec27162_8072_1_2213

omit g in
@[reducible] noncomputable def ec27162_8072_1_2482 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2463

omit g in
@[reducible] noncomputable def ec27162_8072_1_2483 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2466

omit g in
@[reducible] noncomputable def ec27162_8072_1_2503 :
    Nat :=
  Nat.add ec27162_8072_1_2259 ec27162_8072_1_1644

omit g in
@[reducible] noncomputable def ec27162_8072_1_2513 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2503

omit g in
theorem ec27162_8072_1_2523 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec27162_8072_1_1343 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_234 ec27162_8072_1_12) :=
  fun (B : Real) ↦ ec27162_8072_1_1732 B ec27162_8072_1_12 (ec27162_8072_1_1343 B) (ec27162_8072_1_264 B) (ec27162_8072_1_1714 B)

omit g in
theorem ec27162_8072_1_2524 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B)) (ec27162_8072_1_1343 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_234 ec27162_8072_1_12) :=
  fun (B : Real) ↦ ec27162_8072_1_1734 B ec27162_8072_1_12 (ec27162_8072_1_1343 B) (ec27162_8072_1_264 B) (ec27162_8072_1_1714 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2598 :
    Nat :=
  Nat.add ec27162_8072_1_2408 ec27162_8072_1_1826

omit g in
@[reducible] noncomputable def ec27162_8072_1_2603 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2598

omit g in
@[reducible] noncomputable def ec27162_8072_1_2605 :
    Nat :=
  Nat.add ec27162_8072_1_2139 ec27162_8072_1_2313

omit g in
@[reducible] noncomputable def ec27162_8072_1_2631 :
    Nat :=
  Nat.add ec27162_8072_1_2343 ec27162_8072_1_2170

omit g in
theorem ec27162_8072_1_2646 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_234 (nat_lit 1)) :=
  fun (B : Real) ↦ ec27162_8072_1_1732 B (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec27162_8072_1_2522 B)

omit g in
theorem ec27162_8072_1_2647 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_8072_1_234 (ec27162_8072_1_1630 B)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_234 (nat_lit 1)) :=
  fun (B : Real) ↦ ec27162_8072_1_1734 B (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec27162_8072_1_2522 B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2656 :
    Nat :=
  Nat.add ec27162_8072_1_2385 ec27162_8072_1_2306

omit g in
@[reducible] noncomputable def ec27162_8072_1_2660 :
    Nat :=
  Nat.add ec27162_8072_1_2454 ec27162_8072_1_2249

omit g in
@[reducible] noncomputable def ec27162_8072_1_2681 :
    Nat :=
  Nat.add ec27162_8072_1_2332 ec27162_8072_1_2483

omit g in
@[reducible] noncomputable def ec27162_8072_1_2720 :
    Nat :=
  Nat.add ec27162_8072_1_2513 ec27162_8072_1_2482

omit g in
@[reducible] noncomputable def ec27162_8072_1_2789 :
    Nat :=
  Nat.add ec27162_8072_1_2605 ec27162_8072_1_2656

omit g in
@[reducible] noncomputable def ec27162_8072_1_2792 :
    Nat :=
  Nat.add ec27162_8072_1_2603 ec27162_8072_1_2660

omit g in
theorem ec27162_8072_1_2794 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec27162_8072_1_490 ec27162_8072_1_1667) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_490 (nat_lit 1)) :=
  ec27162_8072_1_1868 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec27162_8072_1_2759

omit g in
theorem ec27162_8072_1_2809 :
    ∀ (H B K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2804 H B K) (Nat.mul (Nat.succ n) k) s :=
  fun (H B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2804 H B K)

omit g in
theorem ec27162_8072_1_2824 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1962504) ec27162_8072_1_471 (ec27162_8072_1_1755 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec27162_8072_1_276) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_471 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_1979 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1962504)) (ec27162_8072_1_2780 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2840 :
    Nat :=
  Nat.add ec27162_8072_1_2681 ec27162_8072_1_2720

omit g in
theorem ec27162_8072_1_2864 :
    ∀ (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 335240) ec27162_8072_1_491 (ec27162_8072_1_2031 H)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_491 (nat_lit 1)) :=
  fun (H : Real) ↦ ec27162_8072_1_2164 H (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 335240)) (ec27162_8072_1_2828 H)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2868 :
    Nat :=
  Nat.add ec27162_8072_1_2631 ec27162_8072_1_2789

omit g in
@[reducible] noncomputable def ec27162_8072_1_2907 :
    Nat :=
  Nat.add ec27162_8072_1_2792 ec27162_8072_1_2840

omit g in
theorem ec27162_8072_1_2914 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_1197 ec27162_8072_1_417 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec27162_8072_1_220 ec27162_8072_1_1516 (Nat.add ec27162_8072_1_673 ec27162_8072_1_468) ec27162_8072_1_1197 ec27162_8072_1_417 (Nat.mul (nat_lit 10) ec27162_8072_1_474) (Nat.mul (nat_lit 7) ec27162_8072_1_352) (ec27162_8072_1_1670 ec27162_8072_1_1179 ec27162_8072_1_474 (nat_lit 10) (ec27162_8072_1_1656 ec27162_8072_1_119 ec27162_8072_1_1179 ec27162_8072_1_695 ec27162_8072_1_1661)) (ec27162_8072_1_1686 ec27162_8072_1_276 ec27162_8072_1_352 (nat_lit 7) (ec27162_8072_1_1663 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27162_8072_1_2488)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1657 ec27162_8072_1_1206 ec27162_8072_1_427 ec27162_8072_1_673 ec27162_8072_1_468 (ec27162_8072_1_1686 ec27162_8072_1_1179 ec27162_8072_1_513 (nat_lit 100) (ec27162_8072_1_1663 ec27162_8072_1_119 ec27162_8072_1_1179 ec27162_8072_1_695 ec27162_8072_1_1661)) (ec27162_8072_1_1670 ec27162_8072_1_276 ec27162_8072_1_297 (nat_lit 70) (ec27162_8072_1_1656 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec27162_8072_1_2488)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

omit g in
theorem ec27162_8072_1_2942 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_1493 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec27162_8072_1_232 ec27162_8072_1_1800 (Nat.add ec27162_8072_1_767 ec27162_8072_1_1135) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_1493 (nat_lit 0) (ec27162_8072_1_242 ec27162_8072_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec27162_8072_1_1967) (ec27162_8072_1_1958 ec27162_8072_1_35 ec27162_8072_1_1493 ec27162_8072_1_601 ec27162_8072_1_1960) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1967 ec27162_8072_1_767 ec27162_8072_1_1135 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_1967 ec27162_8072_1_489 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1967 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 (nat_lit 0) ec27162_8072_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec27162_8072_1_1967) (ec27162_8072_1_1972 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_8072_1_2614) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_8072_1_1967 ec27162_8072_1_388 ec27162_8072_1_1493 ec27162_8072_1_521 ec27162_8072_1_496 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec27162_8072_1_1967 ec27162_8072_1_276 ec27162_8072_1_364 (nat_lit 10000000000) (ec27162_8072_1_1958 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec27162_8072_1_2614)) (ec27162_8072_1_1972 ec27162_8072_1_35 ec27162_8072_1_1493 ec27162_8072_1_601 ec27162_8072_1_1960) ec27162_8072_1_2159))

omit g in
theorem ec27162_8072_1_2945 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_8072_1_1493) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec27162_8072_1_1493 B (ec27162_8072_1_923 A D κ H c B K g) ec27162_8072_1_2942

omit g in
theorem ec27162_8072_1_2946 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_1493 B ec27162_8072_1_2942 (ec27162_8072_1_923 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_2949 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (ec27162_8072_1_154 H B).1 (ec27162_8072_1_2946 A D κ H c B K g) (ec27162_8072_1_1603 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_2950 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) B H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false H)) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ (ec27162_8072_1_154 H B).2.2.2.2.2.2.2.2.2.2.1 (ec27162_8072_1_2949 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_2951 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_8072_1_1343 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 100))) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2312 B (ec27162_8072_1_2946 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_2960 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_425 ec27162_8072_1_251 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec27162_8072_1_316 ec27162_8072_1_1731 (Nat.add ec27162_8072_1_1255 ec27162_8072_1_1316) ec27162_8072_1_425 ec27162_8072_1_251 (Nat.mul (nat_lit 69) ec27162_8072_1_459) (Nat.mul (nat_lit 100) ec27162_8072_1_860) (ec27162_8072_1_1949 ec27162_8072_1_276 ec27162_8072_1_459 (nat_lit 69) (ec27162_8072_1_1916 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec27162_8072_1_2716)) (ec27162_8072_1_1937 ec27162_8072_1_137 ec27162_8072_1_860 (nat_lit 100) (ec27162_8072_1_1914 ec27162_8072_1_164 ec27162_8072_1_137 ec27162_8072_1_1512 ec27162_8072_1_1908)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1930 ec27162_8072_1_1255 ec27162_8072_1_1316 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1930 ec27162_8072_1_425 ec27162_8072_1_1206 ec27162_8072_1_717 ec27162_8072_1_881 (ec27162_8072_1_1937 ec27162_8072_1_276 ec27162_8072_1_534 (nat_lit 69) (ec27162_8072_1_1914 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec27162_8072_1_2716)) (ec27162_8072_1_1949 ec27162_8072_1_1179 ec27162_8072_1_655 (nat_lit 100) (ec27162_8072_1_1916 ec27162_8072_1_53 ec27162_8072_1_1179 ec27162_8072_1_747 ec27162_8072_1_2590)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_1930 ec27162_8072_1_1269 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_8072_1_1930 ec27162_8072_1_1179 ec27162_8072_1_137 ec27162_8072_1_722 ec27162_8072_1_861 (ec27162_8072_1_1914 ec27162_8072_1_53 ec27162_8072_1_1179 ec27162_8072_1_747 ec27162_8072_1_2590) (ec27162_8072_1_1916 ec27162_8072_1_164 ec27162_8072_1_137 ec27162_8072_1_1512 ec27162_8072_1_1908) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

omit g in
theorem ec27162_8072_1_2969 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_249 ec27162_8072_1_417 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec27162_8072_1_325 ec27162_8072_1_1733 (Nat.add ec27162_8072_1_1271 ec27162_8072_1_1314) ec27162_8072_1_249 ec27162_8072_1_417 (Nat.mul (nat_lit 10) ec27162_8072_1_835) (Nat.mul (nat_lit 7) ec27162_8072_1_460) (ec27162_8072_1_1938 ec27162_8072_1_137 ec27162_8072_1_835 (nat_lit 10) (ec27162_8072_1_1902 ec27162_8072_1_199 ec27162_8072_1_137 ec27162_8072_1_1523 ec27162_8072_1_1924)) (ec27162_8072_1_1948 ec27162_8072_1_276 ec27162_8072_1_460 (nat_lit 7) (ec27162_8072_1_1926 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec27162_8072_1_2718)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1931 ec27162_8072_1_1271 ec27162_8072_1_1314 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1931 ec27162_8072_1_1197 ec27162_8072_1_417 ec27162_8072_1_924 ec27162_8072_1_714 (ec27162_8072_1_1948 ec27162_8072_1_1179 ec27162_8072_1_694 (nat_lit 10) (ec27162_8072_1_1926 ec27162_8072_1_116 ec27162_8072_1_1179 ec27162_8072_1_625 ec27162_8072_1_2591)) (ec27162_8072_1_1938 ec27162_8072_1_276 ec27162_8072_1_540 (nat_lit 7) (ec27162_8072_1_1902 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec27162_8072_1_2718)) ec27162_8072_1_2914) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_1931 ec27162_8072_1_1247 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec27162_8072_1_1931 ec27162_8072_1_137 ec27162_8072_1_1179 ec27162_8072_1_809 ec27162_8072_1_740 (ec27162_8072_1_1926 ec27162_8072_1_199 ec27162_8072_1_137 ec27162_8072_1_1523 ec27162_8072_1_1924) (ec27162_8072_1_1902 ec27162_8072_1_116 ec27162_8072_1_1179 ec27162_8072_1_625 ec27162_8072_1_2591) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))

omit g in
theorem ec27162_8072_1_2973 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_436 ec27162_8072_1_261 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec27162_8072_1_328 ec27162_8072_1_1361 (Nat.add ec27162_8072_1_1357 ec27162_8072_1_1347) ec27162_8072_1_436 ec27162_8072_1_261 (Nat.mul (nat_lit 20493) ec27162_8072_1_527) (Nat.mul (nat_lit 1280) ec27162_8072_1_713) (ec27162_8072_1_1631 ec27162_8072_1_276 ec27162_8072_1_527 (nat_lit 20493) (ec27162_8072_1_1600 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec27162_8072_1_2608)) (ec27162_8072_1_1632 ec27162_8072_1_141 ec27162_8072_1_713 (nat_lit 1280) (ec27162_8072_1_1604 ec27162_8072_1_65 ec27162_8072_1_141 ec27162_8072_1_682 ec27162_8072_1_2403)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1590 ec27162_8072_1_1357 ec27162_8072_1_1347 Bool.true Bool.false (ec27162_8072_1_1627 ec27162_8072_1_1299 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1590 ec27162_8072_1_436 ec27162_8072_1_245 ec27162_8072_1_757 ec27162_8072_1_1009 (ec27162_8072_1_1632 ec27162_8072_1_276 ec27162_8072_1_530 (nat_lit 20493) (ec27162_8072_1_1604 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec27162_8072_1_2608)) (ec27162_8072_1_1631 ec27162_8072_1_147 ec27162_8072_1_825 (nat_lit 12800) (ec27162_8072_1_1600 ec27162_8072_1_225 ec27162_8072_1_147 ec27162_8072_1_1162 ec27162_8072_1_1586)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec27162_8072_1_287 ec27162_8072_1_1728 (Nat.add ec27162_8072_1_1313 ec27162_8072_1_1401) ec27162_8072_1_436 ec27162_8072_1_245 (Nat.mul (nat_lit 20493) ec27162_8072_1_478) (Nat.mul (nat_lit 12800) ec27162_8072_1_903) (ec27162_8072_1_1950 ec27162_8072_1_276 ec27162_8072_1_478 (nat_lit 20493) (ec27162_8072_1_1904 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec27162_8072_1_2714)) (ec27162_8072_1_1934 ec27162_8072_1_147 ec27162_8072_1_903 (nat_lit 12800) (ec27162_8072_1_1927 ec27162_8072_1_197 ec27162_8072_1_147 ec27162_8072_1_1511 ec27162_8072_1_1915)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_1922 ec27162_8072_1_1313 ec27162_8072_1_1401 Bool.true Bool.false (ec27162_8072_1_1954 ec27162_8072_1_1244 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_1922 ec27162_8072_1_425 ec27162_8072_1_1206 ec27162_8072_1_613 ec27162_8072_1_819 (ec27162_8072_1_1934 ec27162_8072_1_276 ec27162_8072_1_479 (nat_lit 69) (ec27162_8072_1_1927 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec27162_8072_1_2714)) (ec27162_8072_1_1950 ec27162_8072_1_1179 ec27162_8072_1_739 (nat_lit 100) (ec27162_8072_1_1904 ec27162_8072_1_87 ec27162_8072_1_1179 ec27162_8072_1_669 ec27162_8072_1_2587)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec27162_8072_1_1954 ec27162_8072_1_1321 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec27162_8072_1_1922 ec27162_8072_1_1200 ec27162_8072_1_277 ec27162_8072_1_889 ec27162_8072_1_989 (ec27162_8072_1_1934 ec27162_8072_1_1179 ec27162_8072_1_618 (nat_lit 594) (ec27162_8072_1_1927 ec27162_8072_1_87 ec27162_8072_1_1179 ec27162_8072_1_669 ec27162_8072_1_2587)) (ec27162_8072_1_1950 ec27162_8072_1_147 ec27162_8072_1_858 (nat_lit 256) (ec27162_8072_1_1904 ec27162_8072_1_197 ec27162_8072_1_147 ec27162_8072_1_1511 ec27162_8072_1_1915)) ec27162_8072_1_797)))))) (ec27162_8072_1_1627 ec27162_8072_1_1293 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_8072_1_1590 ec27162_8072_1_262 ec27162_8072_1_141 ec27162_8072_1_959 ec27162_8072_1_662 (ec27162_8072_1_1632 ec27162_8072_1_147 ec27162_8072_1_909 (nat_lit 10) (ec27162_8072_1_1604 ec27162_8072_1_225 ec27162_8072_1_147 ec27162_8072_1_1162 ec27162_8072_1_1586)) (ec27162_8072_1_1600 ec27162_8072_1_65 ec27162_8072_1_141 ec27162_8072_1_682 ec27162_8072_1_2403) ec27162_8072_1_401)))

omit g in
theorem ec27162_8072_1_2996 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_1857 (Nat.add ec27162_8072_1_1405 ec27162_8072_1_2302) (Bool.or Bool.true Bool.true) :=
  ec27162_8072_1_1896 ec27162_8072_1_1405 ec27162_8072_1_2302 Bool.true Bool.true (ec27162_8072_1_1901 ec27162_8072_1_1324 Bool.true (nat_lit 12799) (ec27162_8072_1_1884 ec27162_8072_1_425 ec27162_8072_1_251 ec27162_8072_1_898 ec27162_8072_1_977 (ec27162_8072_1_2125 (nat_lit 69) ec27162_8072_1_2794) (ec27162_8072_1_1888 ec27162_8072_1_137 ec27162_8072_1_922 (nat_lit 100) (ec27162_8072_1_1861 ec27162_8072_1_99 ec27162_8072_1_137 ec27162_8072_1_642 ec27162_8072_1_2699)) ec27162_8072_1_2960)) (ec27162_8072_1_1896 ec27162_8072_1_1492 ec27162_8072_1_1802 Bool.true Bool.false (ec27162_8072_1_1901 ec27162_8072_1_1440 Bool.true (nat_lit 99) (ec27162_8072_1_1884 ec27162_8072_1_436 ec27162_8072_1_261 ec27162_8072_1_891 ec27162_8072_1_1108 (ec27162_8072_1_2125 (nat_lit 20493) ec27162_8072_1_2794) (ec27162_8072_1_1888 ec27162_8072_1_141 ec27162_8072_1_1090 (nat_lit 1280) (ec27162_8072_1_1861 ec27162_8072_1_289 ec27162_8072_1_141 ec27162_8072_1_1364 ec27162_8072_1_1870)) ec27162_8072_1_2973)) (ec27162_8072_1_1901 ec27162_8072_1_1738 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_8072_1_1857 ec27162_8072_1_619 ec27162_8072_1_148 ec27162_8072_1_1432 ec27162_8072_1_972 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec27162_8072_1_1857 ec27162_8072_1_249 ec27162_8072_1_141 ec27162_8072_1_1000 ec27162_8072_1_1054 (ec27162_8072_1_1883 ec27162_8072_1_137 ec27162_8072_1_878 (nat_lit 10) (ec27162_8072_1_1868 ec27162_8072_1_99 ec27162_8072_1_137 ec27162_8072_1_642 ec27162_8072_1_2699)) (ec27162_8072_1_1868 ec27162_8072_1_289 ec27162_8072_1_141 ec27162_8072_1_1364 ec27162_8072_1_1870)) (ec27162_8072_1_1861 ec27162_8072_1_205 ec27162_8072_1_148 ec27162_8072_1_1163 ec27162_8072_1_2570) ec27162_8072_1_782)))

omit g in
theorem ec27162_8072_1_3017 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_386 ec27162_8072_1_244 :=
  ec27162_8072_1_729 ec27162_8072_1_1667 (Nat.add ec27162_8072_1_1405 ec27162_8072_1_2302) ec27162_8072_1_386 ec27162_8072_1_244 ec27162_8072_1_908 (Nat.mul (nat_lit 256) ec27162_8072_1_1007) (ec27162_8072_1_1888 ec27162_8072_1_276 ec27162_8072_1_678 (nat_lit 5865) (ec27162_8072_1_1861 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec27162_8072_1_2759)) (ec27162_8072_1_1883 ec27162_8072_1_148 ec27162_8072_1_1007 (nat_lit 256) (ec27162_8072_1_1868 ec27162_8072_1_205 ec27162_8072_1_148 ec27162_8072_1_1163 ec27162_8072_1_2570)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec27162_8072_1_2996

omit g in
theorem ec27162_8072_1_3041 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_2141 (Nat.add ec27162_8072_1_661 ec27162_8072_1_970) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec27162_8072_1_2141 ec27162_8072_1_386 ec27162_8072_1_244 ec27162_8072_1_661 ec27162_8072_1_970 (ec27162_8072_1_2167 ec27162_8072_1_276 ec27162_8072_1_469 (nat_lit 5865) (ec27162_8072_1_2154 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec27162_8072_1_2777)) (ec27162_8072_1_2163 ec27162_8072_1_148 ec27162_8072_1_918 (nat_lit 256) (ec27162_8072_1_2150 ec27162_8072_1_176 ec27162_8072_1_148 ec27162_8072_1_1837 ec27162_8072_1_2140)) ec27162_8072_1_3017

omit g in
theorem ec27162_8072_1_3043 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_2141 ec27162_8072_1_1315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_2141 (Nat.add ec27162_8072_1_1285 ec27162_8072_1_1315) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec27162_8072_1_2141 ec27162_8072_1_1285 ec27162_8072_1_1315 Bool.true Bool.false ec27162_8072_1_3041

omit g in
theorem ec27162_8072_1_3058 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec27162_8072_1_2141 (Nat.add ec27162_8072_1_1285 ec27162_8072_1_1315) (Bool.or Bool.true Bool.false) :=
  ec27162_8072_1_3043 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec27162_8072_1_2141 ec27162_8072_1_1260 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec27162_8072_1_2141 ec27162_8072_1_148 ec27162_8072_1_1536 ec27162_8072_1_917 ec27162_8072_1_743 (ec27162_8072_1_2154 ec27162_8072_1_176 ec27162_8072_1_148 ec27162_8072_1_1837 ec27162_8072_1_2140) (ec27162_8072_1_2150 ec27162_8072_1_16 ec27162_8072_1_1536 ec27162_8072_1_606 ec27162_8072_1_2675) ec27162_8072_1_2100))

omit g in
theorem ec27162_8072_1_3078 :
    @LT.lt.{0} Real Real.instLT ec27162_8072_1_386 ec27162_8072_1_1594 :=
  ec27162_8072_1_525 ec27162_8072_1_2047 ec27162_8072_1_1882 ec27162_8072_1_386 ec27162_8072_1_1594 ec27162_8072_1_652 ec27162_8072_1_926 (ec27162_8072_1_2163 ec27162_8072_1_276 ec27162_8072_1_546 (nat_lit 5865) (ec27162_8072_1_2150 (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec27162_8072_1_2777)) (ec27162_8072_1_2167 ec27162_8072_1_1536 ec27162_8072_1_716 (nat_lit 256) (ec27162_8072_1_2154 ec27162_8072_1_16 ec27162_8072_1_1536 ec27162_8072_1_606 ec27162_8072_1_2675)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec27162_8072_1_3058

omit g in
theorem ec27162_8072_1_3087 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2127 B) (Nat.add ec27162_8072_1_661 ec27162_8072_1_970) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2127 B) ec27162_8072_1_386 ec27162_8072_1_1594 ec27162_8072_1_661 ec27162_8072_1_970 (ec27162_8072_1_2149 B ec27162_8072_1_276 ec27162_8072_1_469 (nat_lit 5865) (ec27162_8072_1_2135 B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_8072_1_2755 B))) (ec27162_8072_1_2152 B ec27162_8072_1_1536 ec27162_8072_1_918 (nat_lit 256) (ec27162_8072_1_2121 B ec27162_8072_1_176 ec27162_8072_1_1536 (ec27162_8072_1_1146 B) (ec27162_8072_1_2123 B))) ec27162_8072_1_3078

omit g in
theorem ec27162_8072_1_3092 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2127 B) ec27162_8072_1_1315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2127 B) (Nat.add ec27162_8072_1_1285 ec27162_8072_1_1315) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2127 B) ec27162_8072_1_1285 ec27162_8072_1_1315 Bool.true Bool.false (ec27162_8072_1_3087 B)

omit g in
theorem ec27162_8072_1_3114 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2127 B) (Nat.add ec27162_8072_1_1285 ec27162_8072_1_1315) (Bool.or Bool.true Bool.false) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3092 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2127 B) ec27162_8072_1_1260 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_2127 B) ec27162_8072_1_1536 (ec27162_8072_1_109 B) ec27162_8072_1_917 ec27162_8072_1_743 (ec27162_8072_1_2135 B ec27162_8072_1_176 ec27162_8072_1_1536 (ec27162_8072_1_1146 B) (ec27162_8072_1_2123 B)) (ec27162_8072_1_2121 B ec27162_8072_1_16 (ec27162_8072_1_109 B) ec27162_8072_1_606 (ec27162_8072_1_2672 B)) (ec27162_8072_1_2945 A D κ H c B K g)))

omit g in
theorem ec27162_8072_1_3121 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LT.lt.{0} Real Real.instLT ec27162_8072_1_386 (ec27162_8072_1_178 B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_525 (ec27162_8072_1_2033 B) ec27162_8072_1_1882 ec27162_8072_1_386 (ec27162_8072_1_178 B) ec27162_8072_1_652 ec27162_8072_1_926 (ec27162_8072_1_2152 B ec27162_8072_1_276 ec27162_8072_1_546 (nat_lit 5865) (ec27162_8072_1_2121 B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec27162_8072_1_2755 B))) (ec27162_8072_1_2149 B (ec27162_8072_1_109 B) ec27162_8072_1_716 (nat_lit 256) (ec27162_8072_1_2135 B ec27162_8072_1_16 (ec27162_8072_1_109 B) ec27162_8072_1_606 (ec27162_8072_1_2672 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec27162_8072_1_3114 A D κ H c B K g)

omit g in
@[reducible] noncomputable def ec27162_8072_1_3401 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_1993 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3402 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_2729 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3406 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_2528 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3416 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_2474 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3435 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_2472 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3481 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_2350 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3488 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_1978 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3499 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_2052 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3502 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_1473 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3503 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_2355 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3508 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_2264 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3523 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_1955 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3540 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_1483 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3552 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_2055 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3572 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_2265 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_3596 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_2241 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_3601 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_1936 H K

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

@[reducible] noncomputable def ec73979_3284_1_1562 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (ι : Type) → Fintype.{0} ι → (ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (ι : Type) (ec_h1 : Fintype.{0} ι) (z : ι → OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) ↦ ec73979_3284_1_1435 g ι ec_h1 z

@[reducible] noncomputable def ec73979_3284_1_1563 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1437 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1564 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1436 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1565 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1433 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1566 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1434 g T p hp

@[reducible] noncomputable def ec73979_3284_1_1567 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (p : Nat) → (hp : Fact (Nat.Prime p)) → @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp) → @ec73979_3284_1_657 g p (ec73979_3284_1_508 p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) (U : @ec73979_3284_1_822 g p (ec73979_3284_1_817 p hp)) ↦ ec73979_3284_1_1439 g p hp U

@[reducible] noncomputable def ec73979_3284_1_1568 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → (p : Nat) → (hp : Fact (Nat.Prime p)) → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) (hp : Fact (Nat.Prime p)) ↦ ec73979_3284_1_1438 g T p hp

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

@[reducible] noncomputable def ec74239_1547_1_315 :
    Nat :=
  Nat.add (nat_lit 0) ec74239_1547_1_309

@[reducible] noncomputable def ec74239_1547_1_325 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec74239_1547_1_309

@[reducible] noncomputable def ec74239_1547_1_343 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2071726446555396221986704364548390911)) ec74239_1547_1_315

@[reducible] noncomputable def ec74239_1547_1_474 :
    Nat :=
  Nat.add ec74239_1547_1_324 ec74239_1547_1_325

@[reducible] noncomputable def ec74239_1547_1_475 :
    Nat :=
  Nat.add ec74239_1547_1_312 ec74239_1547_1_336

@[reducible] noncomputable def ec74239_1547_1_489 :
    Nat :=
  Nat.add ec74239_1547_1_345 ec74239_1547_1_325

@[reducible] noncomputable def ec74239_1547_1_495 :
    Nat :=
  ec74239_1547_1_24 ec74239_1547_1_475

@[reducible] noncomputable def ec74239_1547_1_507 :
    Nat :=
  ec74239_1547_1_19 ec74239_1547_1_502

@[reducible] noncomputable def ec74239_1547_1_512 :
    Nat :=
  Nat.add ec74239_1547_1_395 ec74239_1547_1_325

@[reducible] noncomputable def ec74239_1547_1_516 :
    Nat :=
  Nat.add ec74239_1547_1_371 ec74239_1547_1_362

@[reducible] noncomputable def ec74239_1547_1_520 :
    Nat :=
  ec74239_1547_1_3 ec74239_1547_1_516

@[reducible] noncomputable def ec74239_1547_1_552 :
    Nat :=
  Nat.add ec74239_1547_1_376 ec74239_1547_1_474

@[reducible] noncomputable def ec74239_1547_1_556 :
    Nat :=
  ec74239_1547_1_24 ec74239_1547_1_552

theorem ec74239_1547_1_559 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331 ec74239_1547_1_25 ec74239_1547_1_162 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec74239_1547_1_48 ec74239_1547_1_331 ec74239_1547_1_25 ec74239_1547_1_248 ec74239_1547_1_162 ec74239_1547_1_368

@[reducible] noncomputable def ec74239_1547_1_561 :
    Nat :=
  Nat.add ec74239_1547_1_390 ec74239_1547_1_489

@[reducible] noncomputable def ec74239_1547_1_562 :
    Nat :=
  ec74239_1547_1_19 ec74239_1547_1_561

@[reducible] noncomputable def ec74239_1547_1_571 :
    Nat :=
  Nat.add ec74239_1547_1_450 ec74239_1547_1_512

@[reducible] noncomputable def ec74239_1547_1_572 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 398)) ec74239_1547_1_571

@[reducible] noncomputable def ec74239_1547_1_579 :
    Nat :=
  Nat.add ec74239_1547_1_495 ec74239_1547_1_507

@[reducible] noncomputable def ec74239_1547_1_585 :
    Nat :=
  Nat.add ec74239_1547_1_520 ec74239_1547_1_513

@[reducible] noncomputable def ec74239_1547_1_591 :
    Nat :=
  Nat.add ec74239_1547_1_343 ec74239_1547_1_579

@[reducible] noncomputable def ec74239_1547_1_599 :
    Nat :=
  Nat.add ec74239_1547_1_538 ec74239_1547_1_554

@[reducible] noncomputable def ec74239_1547_1_602 :
    Nat :=
  Nat.add ec74239_1547_1_548 ec74239_1547_1_556

@[reducible] noncomputable def ec74239_1547_1_610 :
    Nat :=
  Nat.add ec74239_1547_1_562 ec74239_1547_1_572

@[reducible] noncomputable def ec74239_1547_1_623 :
    Nat :=
  Nat.add ec74239_1547_1_585 ec74239_1547_1_597

@[reducible] noncomputable def ec74239_1547_1_627 :
    Nat :=
  Nat.add ec74239_1547_1_599 ec74239_1547_1_602

@[reducible] noncomputable def ec74239_1547_1_630 :
    Nat :=
  Nat.add ec74239_1547_1_610 ec74239_1547_1_592

@[reducible] noncomputable def ec74239_1547_1_664 :
    Nat :=
  Nat.add ec74239_1547_1_591 ec74239_1547_1_623

@[reducible] noncomputable def ec74239_1547_1_667 :
    Nat :=
  Nat.add ec74239_1547_1_627 ec74239_1547_1_630

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


