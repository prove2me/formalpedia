-- Prove2me | Definitions.hex_a7.hex_8f.Def_OAIQ844VE337
-- name    : OAIQ844VE337
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:40:35.15617+00:00
-- url     : https://prove2.me/theorems/a78f9f20-51fc-545e-8003-859124157b74
-- title:
--   Definitions bundle OAIQ844VE337 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 204 declarations of OpenAI's Lean: 151 definitions and 53 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1453`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1455`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1462`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1472`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1505`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1507`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1517`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1524`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1557`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1572`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1583`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1609`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1617`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1618`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1624`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1629`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1648`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1651`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1665`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1669`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1676`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1681`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1698`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1701`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1704`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1706`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1709`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1713`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1747`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1752`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1753`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1762`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1777`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1781`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1785`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1811`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1812`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1813`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1858`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1860` and 111 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE315`, `OAIQ844VE317`, `OAIQ844VE319` and `OAIQ844VE323` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE348`, `OAIQ844VE349`, `OAIQ844VE350` and `OAIQ844VE353`.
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
import Definitions.hex_a1.hex_27.Def_OAIQ844VE315
import Definitions.hex_51.hex_40.Def_OAIQ844VE317
import Definitions.hex_3c.hex_2e.Def_OAIQ844VE319
import Definitions.hex_73.hex_86.Def_OAIQ844VE323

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
@[reducible] noncomputable def ec27162_8072_1_1453 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1431

omit g in
@[reducible] noncomputable def ec27162_8072_1_1455 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1431

omit g in
@[reducible] noncomputable def ec27162_8072_1_1462 :
    Nat :=
  ec27162_8072_1_1455 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1472 :
    Nat :=
  ec27162_8072_1_1453 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1505 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_47

omit g in
@[reducible] noncomputable def ec27162_8072_1_1507 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_47

omit g in
@[reducible] noncomputable def ec27162_8072_1_1517 :
    Nat :=
  Nat.mul (nat_lit 69) ec27162_8072_1_1462

omit g in
@[reducible] noncomputable def ec27162_8072_1_1524 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_1472

omit g in
@[reducible] noncomputable def ec27162_8072_1_1557 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_179

omit g in
@[reducible] noncomputable def ec27162_8072_1_1572 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_179

omit g in
@[reducible] noncomputable def ec27162_8072_1_1583 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20492)) ec27162_8072_1_1524

omit g in
@[reducible] noncomputable def ec27162_8072_1_1609 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_311

omit g in
@[reducible] noncomputable def ec27162_8072_1_1617 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_311

omit g in
@[reducible] noncomputable def ec27162_8072_1_1618 :
    Nat :=
  Nat.mul (nat_lit 594) ec27162_8072_1_1557

omit g in
@[reducible] noncomputable def ec27162_8072_1_1624 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_8072_1_1572

omit g in
@[reducible] noncomputable def ec27162_8072_1_1629 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1572

omit g in
@[reducible] noncomputable def ec27162_8072_1_1648 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_518

omit g in
@[reducible] noncomputable def ec27162_8072_1_1651 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_518

omit g in
@[reducible] noncomputable def ec27162_8072_1_1665 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1647

omit g in
@[reducible] noncomputable def ec27162_8072_1_1669 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_691

omit g in
@[reducible] noncomputable def ec27162_8072_1_1676 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_691

omit g in
@[reducible] noncomputable def ec27162_8072_1_1681 :
    Nat :=
  ec27162_8072_1_1665 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1698 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_845

omit g in
@[reducible] noncomputable def ec27162_8072_1_1701 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_8072_1_1681

omit g in
@[reducible] noncomputable def ec27162_8072_1_1704 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_845

omit g in
@[reducible] noncomputable def ec27162_8072_1_1706 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_1681

omit g in
@[reducible] noncomputable def ec27162_8072_1_1709 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_76

omit g in
@[reducible] noncomputable def ec27162_8072_1_1713 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_8072_1_1681

omit g in
@[reducible] noncomputable def ec27162_8072_1_1747 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_174

omit g in
@[reducible] noncomputable def ec27162_8072_1_1752 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_994

omit g in
@[reducible] noncomputable def ec27162_8072_1_1753 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_994

omit g in
@[reducible] noncomputable def ec27162_8072_1_1762 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 805306241792939832319)) ec27162_8072_1_1706

omit g in
@[reducible] noncomputable def ec27162_8072_1_1777 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_1045

omit g in
@[reducible] noncomputable def ec27162_8072_1_1781 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_366

omit g in
@[reducible] noncomputable def ec27162_8072_1_1785 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_1045

omit g in
@[reducible] noncomputable def ec27162_8072_1_1811 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_1132

omit g in
@[reducible] noncomputable def ec27162_8072_1_1812 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_1132

omit g in
@[reducible] noncomputable def ec27162_8072_1_1813 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_535

omit g in
@[reducible] noncomputable def ec27162_8072_1_1858 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_1174

omit g in
@[reducible] noncomputable def ec27162_8072_1_1860 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_1174

omit g in
@[reducible] noncomputable def ec27162_8072_1_1862 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_8072_1_1811

omit g in
@[reducible] noncomputable def ec27162_8072_1_1867 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_1812

omit g in
@[reducible] noncomputable def ec27162_8072_1_1876 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_697

omit g in
@[reducible] noncomputable def ec27162_8072_1_1919 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_897

omit g in
@[reducible] noncomputable def ec27162_8072_1_1920 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_1211

omit g in
@[reducible] noncomputable def ec27162_8072_1_1928 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_1211

omit g in
@[reducible] noncomputable def ec27162_8072_1_1973 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_1263

omit g in
@[reducible] noncomputable def ec27162_8072_1_1974 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_1263

omit g in
@[reducible] noncomputable def ec27162_8072_1_1977 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1002

omit g in
@[reducible] noncomputable def ec27162_8072_1_2005 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_1290

omit g in
@[reducible] noncomputable def ec27162_8072_1_2009 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_1290

omit g in
@[reducible] noncomputable def ec27162_8072_1_2018 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1153

omit g in
@[reducible] noncomputable def ec27162_8072_1_2020 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_1340

omit g in
@[reducible] noncomputable def ec27162_8072_1_2026 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_1340

omit g in
@[reducible] noncomputable def ec27162_8072_1_2038 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1177

omit g in
@[reducible] noncomputable def ec27162_8072_1_2040 :
    Nat :=
  ec27162_8072_1_1453 ec27162_8072_1_1387

omit g in
@[reducible] noncomputable def ec27162_8072_1_2044 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_8072_1_2020

omit g in
@[reducible] noncomputable def ec27162_8072_1_2048 :
    Nat :=
  ec27162_8072_1_1455 ec27162_8072_1_1387

omit g in
@[reducible] noncomputable def ec27162_8072_1_2066 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1207

omit g in
@[reducible] noncomputable def ec27162_8072_1_2085 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1252

omit g in
@[reducible] noncomputable def ec27162_8072_1_2109 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1300

omit g in
@[reducible] noncomputable def ec27162_8072_1_2122 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1326

omit g in
@[reducible] noncomputable def ec27162_8072_1_2165 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1379

omit g in
@[reducible] noncomputable def ec27162_8072_1_2196 :
    Nat :=
  Nat.add ec27162_8072_1_1507 ec27162_8072_1_1624

omit g in
@[reducible] noncomputable def ec27162_8072_1_2198 :
    Nat :=
  Nat.add ec27162_8072_1_1517 ec27162_8072_1_1629

omit g in
@[reducible] noncomputable def ec27162_8072_1_2203 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1471

omit g in
@[reducible] noncomputable def ec27162_8072_1_2220 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1506

omit g in
@[reducible] noncomputable def ec27162_8072_1_2222 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 296)) ec27162_8072_1_2198

omit g in
@[reducible] noncomputable def ec27162_8072_1_2233 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1580

omit g in
@[reducible] noncomputable def ec27162_8072_1_2236 :
    Nat :=
  Nat.add ec27162_8072_1_1505 ec27162_8072_1_1676

omit g in
@[reducible] noncomputable def ec27162_8072_1_2261 :
    Nat :=
  Nat.add ec27162_8072_1_1617 ec27162_8072_1_1651

omit g in
@[reducible] noncomputable def ec27162_8072_1_2262 :
    Nat :=
  ec27162_8072_1_1665 ec27162_8072_1_1628

omit g in
@[reducible] noncomputable def ec27162_8072_1_2271 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2236

omit g in
@[reducible] noncomputable def ec27162_8072_1_2294 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2261

omit g in
@[reducible] noncomputable def ec27162_8072_1_2318 :
    Nat :=
  Nat.add ec27162_8072_1_1648 ec27162_8072_1_1752

omit g in
@[reducible] noncomputable def ec27162_8072_1_2330 :
    Nat :=
  Nat.add ec27162_8072_1_1747 ec27162_8072_1_1701

omit g in
@[reducible] noncomputable def ec27162_8072_1_2331 :
    Nat :=
  Nat.add ec27162_8072_1_1618 ec27162_8072_1_1867

omit g in
@[reducible] noncomputable def ec27162_8072_1_2340 :
    Nat :=
  ec27162_8072_1_121 ec27162_8072_1_2331

omit g in
@[reducible] noncomputable def ec27162_8072_1_2357 :
    Nat :=
  Nat.add ec27162_8072_1_1753 ec27162_8072_1_1777

omit g in
@[reducible] noncomputable def ec27162_8072_1_2359 :
    Nat :=
  Nat.add ec27162_8072_1_1973 ec27162_8072_1_1609

omit g in
@[reducible] noncomputable def ec27162_8072_1_2372 :
    Nat :=
  Nat.add ec27162_8072_1_1557 ec27162_8072_1_2026

omit g in
@[reducible] noncomputable def ec27162_8072_1_2374 :
    Nat :=
  Nat.add ec27162_8072_1_1876 ec27162_8072_1_1701

omit g in
@[reducible] noncomputable def ec27162_8072_1_2381 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2357

omit g in
@[reducible] noncomputable def ec27162_8072_1_2387 :
    Nat :=
  ec27162_8072_1_100 ec27162_8072_1_2372

omit g in
@[reducible] noncomputable def ec27162_8072_1_2415 :
    Nat :=
  Nat.add ec27162_8072_1_1862 ec27162_8072_1_1860

omit g in
@[reducible] noncomputable def ec27162_8072_1_2417 :
    Nat :=
  Nat.add ec27162_8072_1_2018 ec27162_8072_1_1701

omit g in
@[reducible] noncomputable def ec27162_8072_1_2433 :
    Nat :=
  Nat.add ec27162_8072_1_2048 ec27162_8072_1_1698

omit g in
@[reducible] noncomputable def ec27162_8072_1_2440 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2415

omit g in
@[reducible] noncomputable def ec27162_8072_1_2443 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2433

omit g in
@[reducible] noncomputable def ec27162_8072_1_2473 :
    Nat :=
  Nat.add ec27162_8072_1_2044 ec27162_8072_1_1858

omit g in
theorem ec27162_8072_1_2475 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235552526344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235552526344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235552526344) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_335 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B)

omit g in
theorem ec27162_8072_1_2477 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_350 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2480 :
    Nat :=
  Nat.add ec27162_8072_1_1974 ec27162_8072_1_2009

omit g in
@[reducible] noncomputable def ec27162_8072_1_2487 :
    Nat :=
  Nat.add ec27162_8072_1_1583 ec27162_8072_1_2222

omit g in
@[reducible] noncomputable def ec27162_8072_1_2496 :
    Nat :=
  Nat.add ec27162_8072_1_2040 ec27162_8072_1_2005

omit g in
@[reducible] noncomputable def ec27162_8072_1_2505 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2496

omit g in
theorem ec27162_8072_1_2526 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235556982788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235556982788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_365 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B)

omit g in
theorem ec27162_8072_1_2529 :
    ∀ (H B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43235556982788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43235556982788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43235556982788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_365 d) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B)

omit g in
theorem ec27162_8072_1_2531 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2528 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_2528 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2533 :
    Nat :=
  Nat.add ec27162_8072_1_1920 ec27162_8072_1_2196

omit g in
@[reducible] noncomputable def ec27162_8072_1_2534 :
    Nat :=
  Nat.add ec27162_8072_1_2066 ec27162_8072_1_2085

omit g in
@[reducible] noncomputable def ec27162_8072_1_2547 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2533

omit g in
@[reducible] noncomputable def ec27162_8072_1_2549 :
    Nat :=
  Nat.add ec27162_8072_1_1704 ec27162_8072_1_2318

omit g in
@[reducible] noncomputable def ec27162_8072_1_2552 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2549

omit g in
@[reducible] noncomputable def ec27162_8072_1_2560 :
    Nat :=
  Nat.add ec27162_8072_1_1669 ec27162_8072_1_2359

omit g in
@[reducible] noncomputable def ec27162_8072_1_2566 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2560

omit g in
theorem ec27162_8072_1_2569 :
    ∀ (H B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) ec27162_8072_1_276 ec27162_8072_1_531 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_531) :=
  fun (H B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2528 H B) ec27162_8072_1_276 ec27162_8072_1_531

omit g in
@[reducible] noncomputable def ec27162_8072_1_2586 :
    Nat :=
  Nat.add ec27162_8072_1_2233 ec27162_8072_1_2165

omit g in
@[reducible] noncomputable def ec27162_8072_1_2593 :
    Nat :=
  Nat.add ec27162_8072_1_2203 ec27162_8072_1_2220

omit g in
@[reducible] noncomputable def ec27162_8072_1_2595 :
    Nat :=
  ec27162_8072_1_103 ec27162_8072_1_2586

omit g in
@[reducible] noncomputable def ec27162_8072_1_2622 :
    Nat :=
  Nat.add ec27162_8072_1_2473 ec27162_8072_1_1785

omit g in
@[reducible] noncomputable def ec27162_8072_1_2626 :
    Nat :=
  Nat.add ec27162_8072_1_2294 ec27162_8072_1_2271

omit g in
@[reducible] noncomputable def ec27162_8072_1_2628 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2622

omit g in
@[reducible] noncomputable def ec27162_8072_1_2635 :
    Nat :=
  Nat.add ec27162_8072_1_2480 ec27162_8072_1_1928

omit g in
@[reducible] noncomputable def ec27162_8072_1_2638 :
    Nat :=
  ec27162_8072_1_124 ec27162_8072_1_2635

omit g in
@[reducible] noncomputable def ec27162_8072_1_2684 :
    Nat :=
  Nat.add ec27162_8072_1_2340 ec27162_8072_1_2487

omit g in
@[reducible] noncomputable def ec27162_8072_1_2691 :
    Nat :=
  Nat.add ec27162_8072_1_2440 ec27162_8072_1_2443

omit g in
@[reducible] noncomputable def ec27162_8072_1_2702 :
    Nat :=
  Nat.add ec27162_8072_1_2505 ec27162_8072_1_2387

omit g in
theorem ec27162_8072_1_2708 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_193 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2003 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43235552526336)) (ec27162_8072_1_2624 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2746 :
    Nat :=
  Nat.add ec27162_8072_1_2381 ec27162_8072_1_2628

omit g in
@[reducible] noncomputable def ec27162_8072_1_2753 :
    Nat :=
  Nat.add ec27162_8072_1_2566 ec27162_8072_1_2547

omit g in
@[reducible] noncomputable def ec27162_8072_1_2770 :
    Nat :=
  Nat.add ec27162_8072_1_2552 ec27162_8072_1_2638

omit g in
theorem ec27162_8072_1_2785 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) ec27162_8072_1_207 (ec27162_8072_1_2075 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2478 H B ec27162_8072_1_207 (ec27162_8072_1_1535 H B) (ec27162_8072_1_2075 H B) (ec27162_8072_1_2476 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2825 :
    Nat :=
  Nat.add ec27162_8072_1_2702 ec27162_8072_1_2626

omit g in
theorem ec27162_8072_1_2845 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)

omit g in
theorem ec27162_8072_1_2846 :
    ∀ (H c B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1431 d) :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)

omit g in
theorem ec27162_8072_1_2848 :
    ∀ (H c B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) d t :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)

omit g in
theorem ec27162_8072_1_2849 :
    ∀ (H c B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 661572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 661572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 661572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1431 d) :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)

omit g in
theorem ec27162_8072_1_2851 :
    ∀ (H c B : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add k l) (Bool.or s t) :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_2847 H c B)

omit g in
theorem ec27162_8072_1_2852 :
    ∀ (H c B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_2847 H c B)

omit g in
theorem ec27162_8072_1_2853 :
    ∀ (H c B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.mul (Nat.succ n) k) s :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_2847 H c B)

omit g in
theorem ec27162_8072_1_2855 :
    ∀ (H c B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add k l) Bool.false :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_2847 H c B)

omit g in
theorem ec27162_8072_1_2856 :
    ∀ (H c B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_2847 H c B)

omit g in
theorem ec27162_8072_1_2858 :
    ∀ (H c B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add k l) Bool.false :=
  fun (H c B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_2847 H c B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2863 :
    Nat :=
  Nat.add ec27162_8072_1_2746 ec27162_8072_1_2691

omit g in
theorem ec27162_8072_1_2866 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) ec27162_8072_1_45 ec27162_8072_1_759 :=
  fun (H B : Real) ↦ ec27162_8072_1_2478 H B ec27162_8072_1_45 (ec27162_8072_1_1786 H B) ec27162_8072_1_759 (ec27162_8072_1_2785 H B)

omit g in
theorem ec27162_8072_1_2871 :
    ∀ (H c B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) ec27162_8072_1_1179 ec27162_8072_1_1572 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_1179) (Nat.mul n ec27162_8072_1_1572) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2852 H c B ec27162_8072_1_1179 ec27162_8072_1_1572

omit g in
@[reducible] noncomputable def ec27162_8072_1_2882 :
    Nat :=
  Nat.add ec27162_8072_1_2770 ec27162_8072_1_2753

omit g in
@[reducible] noncomputable def ec27162_8072_1_2885 :
    Nat :=
  Nat.add ec27162_8072_1_2684 ec27162_8072_1_2825

omit g in
theorem ec27162_8072_1_2897 :
    ∀ (H B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B)) ec27162_8072_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_365 (nat_lit 1)) :=
  fun (H B : Real) ↦ ec27162_8072_1_2529 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43235556982788)) (ec27162_8072_1_2877 H B)

omit g in
@[reducible] noncomputable def ec27162_8072_1_2931 :
    Nat :=
  Nat.add ec27162_8072_1_2863 ec27162_8072_1_2882

omit g in
theorem ec27162_8072_1_2941 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_1387 (ec27162_8072_1_2827 H c B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_1387 (ec27162_8072_1_7 c) (ec27162_8072_1_2827 H c B) (ec27162_8072_1_2845 H c B)

omit g in
theorem ec27162_8072_1_2957 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_1340 (ec27162_8072_1_2802 H c B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_1340 ec27162_8072_1_137 (ec27162_8072_1_2802 H c B) (ec27162_8072_1_2941 H c B)

omit g in
theorem ec27162_8072_1_2967 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_1290 (ec27162_8072_1_2782 H c B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_1290 (ec27162_8072_1_253 c) (ec27162_8072_1_2782 H c B) (ec27162_8072_1_2957 H c B)

omit g in
theorem ec27162_8072_1_2971 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_1263 (ec27162_8072_1_2764 H c B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_1263 (ec27162_8072_1_108 H) (ec27162_8072_1_2764 H c B) (ec27162_8072_1_2967 H c B)

omit g in
theorem ec27162_8072_1_2975 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_1211 (ec27162_8072_1_2745 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_1211 (ec27162_8072_1_946 H c) (ec27162_8072_1_2745 H B) (ec27162_8072_1_2971 H c B)

omit g in
theorem ec27162_8072_1_2979 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_1174 (ec27162_8072_1_2719 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_1174 ec27162_8072_1_144 (ec27162_8072_1_2719 H B) (ec27162_8072_1_2975 H c B)

omit g in
theorem ec27162_8072_1_2982 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_1132 (ec27162_8072_1_2689 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_1132 ec27162_8072_1_147 (ec27162_8072_1_2689 H B) (ec27162_8072_1_2979 H c B)

omit g in
theorem ec27162_8072_1_2984 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_1045 (ec27162_8072_1_2667 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_1045 ec27162_8072_1_135 (ec27162_8072_1_2667 H B) (ec27162_8072_1_2982 H c B)

omit g in
theorem ec27162_8072_1_2990 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_994 (ec27162_8072_1_2641 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_994 ec27162_8072_1_151 (ec27162_8072_1_2641 H B) (ec27162_8072_1_2984 H c B)

omit g in
theorem ec27162_8072_1_2991 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_845 (ec27162_8072_1_2535 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_845 (ec27162_8072_1_1410 B) (ec27162_8072_1_2535 H B) (ec27162_8072_1_2990 H c B)

omit g in
theorem ec27162_8072_1_2992 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_691 (ec27162_8072_1_2418 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_691 (ec27162_8072_1_933 H B) (ec27162_8072_1_2418 H B) (ec27162_8072_1_2991 H c B)

omit g in
theorem ec27162_8072_1_2994 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_518 (ec27162_8072_1_2326 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_518 (ec27162_8072_1_109 B) (ec27162_8072_1_2326 H B) (ec27162_8072_1_2992 H c B)

omit g in
theorem ec27162_8072_1_2998 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) (ec27162_8072_1_263 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1431 ec27162_8072_1_311) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2849 H c B ec27162_8072_1_311 (ec27162_8072_1_263 B) (ec27162_8072_1_2221 H B) (ec27162_8072_1_2994 H c B)

omit g in
theorem ec27162_8072_1_2999 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_311 (ec27162_8072_1_2221 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_311 (ec27162_8072_1_263 B) (ec27162_8072_1_2221 H B) (ec27162_8072_1_2994 H c B)

omit g in
theorem ec27162_8072_1_3009 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) ec27162_8072_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1431 ec27162_8072_1_179) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2849 H c B ec27162_8072_1_179 ec27162_8072_1_1179 (ec27162_8072_1_1835 H B) (ec27162_8072_1_2999 H c B)

omit g in
theorem ec27162_8072_1_3011 :
    ∀ (H c B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B) ec27162_8072_1_179 (ec27162_8072_1_1835 H B) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2848 H c B ec27162_8072_1_179 ec27162_8072_1_1179 (ec27162_8072_1_1835 H B) (ec27162_8072_1_2999 H c B)

omit g in
theorem ec27162_8072_1_3025 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 661572) ec27162_8072_1_1431 (ec27162_8072_1_2835 H c B)) (ec27162_8072_1_1537 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1431 ec27162_8072_1_47) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2849 H c B ec27162_8072_1_47 (ec27162_8072_1_1537 H B) ec27162_8072_1_631 (ec27162_8072_1_3011 H c B)

omit g in
theorem ec27162_8072_1_3028 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec27162_8072_1_1179) (Nat.mul (nat_lit 2) ec27162_8072_1_1572) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2871 H c B (nat_lit 2) (ec27162_8072_1_3009 H c B)

omit g in
theorem ec27162_8072_1_3040 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) ec27162_8072_1_1218 ec27162_8072_1_1624 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1537 H B) ec27162_8072_1_1218) (Nat.add ec27162_8072_1_1507 ec27162_8072_1_1624) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2856 H c B (ec27162_8072_1_1537 H B) ec27162_8072_1_1218 ec27162_8072_1_1507 ec27162_8072_1_1624 (ec27162_8072_1_3025 H c B)

omit g in
theorem ec27162_8072_1_3084 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_108 H) (ec27162_8072_1_263 B)) (Nat.add ec27162_8072_1_1973 ec27162_8072_1_1609) :=
  fun (H c B : Real) ↦ ec27162_8072_1_2856 H c B (ec27162_8072_1_108 H) (ec27162_8072_1_263 B) ec27162_8072_1_1973 ec27162_8072_1_1609 (ec27162_8072_1_2849 H c B ec27162_8072_1_1263 (ec27162_8072_1_108 H) (ec27162_8072_1_2764 H c B) (ec27162_8072_1_2967 H c B)) (ec27162_8072_1_2998 H c B)

omit g in
theorem ec27162_8072_1_3176 :
    ∀ (H c B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2847 H c B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1537 H B) ec27162_8072_1_1218) (Nat.add ec27162_8072_1_1507 ec27162_8072_1_1624) :=
  fun (H c B : Real) ↦ ec27162_8072_1_3040 H c B (ec27162_8072_1_3028 H c B)

omit g in
theorem ec27162_8072_1_3186 :
    ∀ (H c B : Real), @Eq.{1} Real (ec27162_8072_1_933 H B) (ec27162_8072_1_157 H (ec27162_8072_1_263 B)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1669 ec27162_8072_1_2359) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2855 H c B (ec27162_8072_1_933 H B) (ec27162_8072_1_157 H (ec27162_8072_1_263 B)) ec27162_8072_1_1669 ec27162_8072_1_2359 (ec27162_8072_1_2846 H c B ec27162_8072_1_691 (ec27162_8072_1_933 H B) (ec27162_8072_1_2418 H B) (ec27162_8072_1_2991 H c B)) (ec27162_8072_1_3084 H c B)

omit g in
theorem ec27162_8072_1_3225 :
    ∀ (H c B : Real), @LE.le.{0} Real Real.instLE (ec27162_8072_1_946 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1537 H B) ec27162_8072_1_1218) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2847 H c B) (Nat.add ec27162_8072_1_1920 ec27162_8072_1_2196) Bool.false :=
  fun (H c B : Real) ↦ ec27162_8072_1_2858 H c B (ec27162_8072_1_946 H c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_1537 H B) ec27162_8072_1_1218) ec27162_8072_1_1920 ec27162_8072_1_2196 (ec27162_8072_1_2846 H c B ec27162_8072_1_1211 (ec27162_8072_1_946 H c) (ec27162_8072_1_2745 H B) (ec27162_8072_1_2971 H c B)) (ec27162_8072_1_3176 H c B)

omit g in
theorem ec27162_8072_1_3418 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B) ec27162_8072_1_365 (ec27162_8072_1_2494 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2525 H B

omit g in
theorem ec27162_8072_1_3421 :
    ∀ (H B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2528 H B) (Nat.add k l) Bool.true :=
  fun (H B : Real) ↦ ec27162_8072_1_2531 H B

omit g in
theorem ec27162_8072_1_3422 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) ec27162_8072_1_455 (ec27162_8072_1_2508 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2943 H B

omit g in
theorem ec27162_8072_1_3424 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) ec27162_8072_1_703 (ec27162_8072_1_2576 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2936 H B

omit g in
theorem ec27162_8072_1_3430 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B) ec27162_8072_1_190 (ec27162_8072_1_2076 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2821 H B

omit g in
theorem ec27162_8072_1_3431 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B) ec27162_8072_1_335 (ec27162_8072_1_2431 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2471 H B

omit g in
theorem ec27162_8072_1_3434 :
    ∀ (H B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) ec27162_8072_1_276 ec27162_8072_1_531 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2528 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec27162_8072_1_276) (Nat.mul n ec27162_8072_1_531) :=
  fun (H B : Real) ↦ ec27162_8072_1_2569 H B

omit g in
theorem ec27162_8072_1_3437 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) ec27162_8072_1_207 (ec27162_8072_1_2075 H B) :=
  fun (H B : Real) ↦ ec27162_8072_1_2785 H B

omit g in
theorem ec27162_8072_1_3441 :
    ∀ (H B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) ec27162_8072_1_45 ec27162_8072_1_759 :=
  fun (H B : Real) ↦ ec27162_8072_1_2866 H B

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

@[reducible] noncomputable def ec24948_5651_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_192

@[reducible] noncomputable def ec24948_5651_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_208

@[reducible] noncomputable def ec24948_5651_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_205

@[reducible] noncomputable def ec24948_5651_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_214

@[reducible] noncomputable def ec24948_5651_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_296

@[reducible] noncomputable def ec24948_5651_1_352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_331

@[reducible] noncomputable def ec24948_5651_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_352

@[reducible] noncomputable def ec24948_5651_1_1003 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_192) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec24948_5651_1_192 (ec24948_5651_1_548 g T) (ec24948_5651_1_983 g T)

@[reducible] noncomputable def ec24948_5651_1_1004 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_847 g T) (ec24948_5651_1_900 g T)

@[reducible] noncomputable def ec24948_5651_1_1005 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_880 g T (ec24948_5651_1_901 g T)

@[reducible] noncomputable def ec24948_5651_1_1006 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_880 g T (ec24948_5651_1_904 g T)

@[reducible] noncomputable def ec24948_5651_1_1007 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_877 g T (ec24948_5651_1_902 g T)

@[reducible] noncomputable def ec24948_5651_1_1008 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_877 g T (ec24948_5651_1_907 g T)

@[reducible] noncomputable def ec24948_5651_1_1009 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_878 g T (ec24948_5651_1_907 g T)

@[reducible] noncomputable def ec24948_5651_1_1010 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_878 g T (ec24948_5651_1_917 g T)

@[reducible] noncomputable def ec24948_5651_1_1014 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_881 g T (ec24948_5651_1_921 g T)

@[reducible] noncomputable def ec24948_5651_1_1020 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_298) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_298 (ec24948_5651_1_353 g) (ec24948_5651_1_1001 g T)

@[reducible] noncomputable def ec24948_5651_1_1021 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec24948_5651_1_214 (ec24948_5651_1_548 g T) (ec24948_5651_1_997 g T)

@[reducible] noncomputable def ec24948_5651_1_1022 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) ec24948_5651_1_208) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) ec24948_5651_1_208 (ec24948_5651_1_548 g T) (ec24948_5651_1_996 g T)

@[reducible] noncomputable def ec24948_5651_1_1025 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_331) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_331 (ec24948_5651_1_490 g T) (ec24948_5651_1_1002 g T)

@[reducible] noncomputable def ec24948_5651_1_1026 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_315) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_315 (ec24948_5651_1_73 g) (ec24948_5651_1_1020 g T)

@[reducible] noncomputable def ec24948_5651_1_1031 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_352) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_352 (ec24948_5651_1_353 g) (ec24948_5651_1_1025 g T)

@[reducible] noncomputable def ec24948_5651_1_1034 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_351) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_351 ec24948_5651_1_472 (ec24948_5651_1_1026 g T)

@[reducible] noncomputable def ec24948_5651_1_1036 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48848) ec24948_5651_1_379) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48848) ec24948_5651_1_379 (ec24948_5651_1_73 g) (ec24948_5651_1_1031 g T)

@[reducible] noncomputable def ec24948_5651_1_1037 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec24948_5651_1_205) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec24948_5651_1_205 (ec24948_5651_1_809 g T) (ec24948_5651_1_1003 g T)

@[reducible] noncomputable def ec24948_5651_1_1040 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47952) ec24948_5651_1_380) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47952) ec24948_5651_1_380 (ec24948_5651_1_79 g) (ec24948_5651_1_1034 g T)

@[reducible] noncomputable def ec24948_5651_1_1045 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T)

@[reducible] noncomputable def ec24948_5651_1_1051 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_255 (ec24948_5651_1_848 g T) (ec24948_5651_1_1004 g T)

@[reducible] noncomputable def ec24948_5651_1_1052 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_880 g T (ec24948_5651_1_1008 g T)

@[reducible] noncomputable def ec24948_5651_1_1053 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_876 g T (ec24948_5651_1_1009 g T)

@[reducible] noncomputable def ec24948_5651_1_1054 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec24948_5651_1_251) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec24948_5651_1_251 (ec24948_5651_1_809 g T) (ec24948_5651_1_1021 g T)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


