-- Prove2me | Definitions.hex_40.hex_6d.Def_OAIQ844VE369
-- name    : OAIQ844VE369
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:20:07.975486+00:00
-- url     : https://prove2.me/theorems/406db5ac-3d77-5bc8-b2a2-215eb664384d
-- title:
--   Definitions bundle OAIQ844VE369 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 180 declarations of OpenAI's Lean: 135 definitions and 45 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1718`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1724`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1737`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1758`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1775`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1778`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1779`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1782`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1784`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1789`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1818`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1821`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1839`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1844`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1853`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1859`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1864`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1905`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1921`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1961`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1975`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_1995`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2006`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2024`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2042`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2049`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2050`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2064`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2078`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2086`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2089`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2090`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2095`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2108`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2112`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2157` and 95 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE359`, `OAIQ844VE360` and `OAIQ844VE361` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE376`, `OAIQ844VE377` and `OAIQ844VE380`.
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.PrimeFin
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a4.hex_15.Def_OAIQ844VE359
import Definitions.hex_e0.hex_67.Def_OAIQ844VE360
import Definitions.hex_42.hex_9b.Def_OAIQ844VE361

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
@[reducible] noncomputable def ec27162_8072_1_1718 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_8072_1_1697

omit g in
@[reducible] noncomputable def ec27162_8072_1_1724 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_8072_1_1697

omit g in
@[reducible] noncomputable def ec27162_8072_1_1737 :
    Nat :=
  ec27162_8072_1_1718 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1758 :
    Nat :=
  ec27162_8072_1_1724 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_8072_1_1775 :
    Nat :=
  Nat.mul (nat_lit 70) ec27162_8072_1_1758

omit g in
@[reducible] noncomputable def ec27162_8072_1_1778 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_21

omit g in
@[reducible] noncomputable def ec27162_8072_1_1779 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec27162_8072_1_1758

omit g in
@[reducible] noncomputable def ec27162_8072_1_1782 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_21

omit g in
@[reducible] noncomputable def ec27162_8072_1_1784 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec27162_8072_1_1737

omit g in
@[reducible] noncomputable def ec27162_8072_1_1789 :
    Nat :=
  Nat.add (nat_lit 0) ec27162_8072_1_1758

omit g in
@[reducible] noncomputable def ec27162_8072_1_1818 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_183

omit g in
@[reducible] noncomputable def ec27162_8072_1_1821 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_183

omit g in
@[reducible] noncomputable def ec27162_8072_1_1839 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42598399999999989864642559)) ec27162_8072_1_1789

omit g in
@[reducible] noncomputable def ec27162_8072_1_1844 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_318

omit g in
@[reducible] noncomputable def ec27162_8072_1_1853 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_1821

omit g in
@[reducible] noncomputable def ec27162_8072_1_1859 :
    Nat :=
  Nat.mul (nat_lit 595) ec27162_8072_1_1818

omit g in
@[reducible] noncomputable def ec27162_8072_1_1864 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_318

omit g in
@[reducible] noncomputable def ec27162_8072_1_1905 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_528

omit g in
@[reducible] noncomputable def ec27162_8072_1_1921 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_528

omit g in
@[reducible] noncomputable def ec27162_8072_1_1961 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_748

omit g in
@[reducible] noncomputable def ec27162_8072_1_1975 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_748

omit g in
@[reducible] noncomputable def ec27162_8072_1_1995 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_902

omit g in
@[reducible] noncomputable def ec27162_8072_1_2006 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_902

omit g in
@[reducible] noncomputable def ec27162_8072_1_2023 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_952

omit g in
@[reducible] noncomputable def ec27162_8072_1_2024 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_952

omit g in
@[reducible] noncomputable def ec27162_8072_1_2042 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1037

omit g in
@[reducible] noncomputable def ec27162_8072_1_2049 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_8072_1_2023

omit g in
@[reducible] noncomputable def ec27162_8072_1_2050 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1037

omit g in
@[reducible] noncomputable def ec27162_8072_1_2064 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1115

omit g in
@[reducible] noncomputable def ec27162_8072_1_2078 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1115

omit g in
@[reducible] noncomputable def ec27162_8072_1_2086 :
    Nat :=
  Nat.mul (nat_lit 256) ec27162_8072_1_2078

omit g in
@[reducible] noncomputable def ec27162_8072_1_2089 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1168

omit g in
@[reducible] noncomputable def ec27162_8072_1_2090 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1168

omit g in
@[reducible] noncomputable def ec27162_8072_1_2095 :
    Nat :=
  Nat.mul (nat_lit 2) ec27162_8072_1_2064

omit g in
@[reducible] noncomputable def ec27162_8072_1_2108 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1215

omit g in
@[reducible] noncomputable def ec27162_8072_1_2112 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1215

omit g in
@[reducible] noncomputable def ec27162_8072_1_2130 :
    Nat :=
  Nat.mul (nat_lit 1000000000) ec27162_8072_1_2112

omit g in
@[reducible] noncomputable def ec27162_8072_1_2131 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1259

omit g in
@[reducible] noncomputable def ec27162_8072_1_2133 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1259

omit g in
@[reducible] noncomputable def ec27162_8072_1_2157 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1287

omit g in
@[reducible] noncomputable def ec27162_8072_1_2168 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1287

omit g in
@[reducible] noncomputable def ec27162_8072_1_2183 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1330

omit g in
@[reducible] noncomputable def ec27162_8072_1_2187 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1330

omit g in
@[reducible] noncomputable def ec27162_8072_1_2201 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1370

omit g in
@[reducible] noncomputable def ec27162_8072_1_2206 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1370

omit g in
@[reducible] noncomputable def ec27162_8072_1_2214 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1423

omit g in
@[reducible] noncomputable def ec27162_8072_1_2217 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1423

omit g in
@[reducible] noncomputable def ec27162_8072_1_2232 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1464

omit g in
@[reducible] noncomputable def ec27162_8072_1_2244 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1464

omit g in
@[reducible] noncomputable def ec27162_8072_1_2255 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1518

omit g in
@[reducible] noncomputable def ec27162_8072_1_2256 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1518

omit g in
@[reducible] noncomputable def ec27162_8072_1_2283 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1561

omit g in
@[reducible] noncomputable def ec27162_8072_1_2286 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1561

omit g in
@[reducible] noncomputable def ec27162_8072_1_2297 :
    Nat :=
  Nat.mul (nat_lit 10) ec27162_8072_1_2286

omit g in
@[reducible] noncomputable def ec27162_8072_1_2299 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1626

omit g in
@[reducible] noncomputable def ec27162_8072_1_2301 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1626

omit g in
@[reducible] noncomputable def ec27162_8072_1_2309 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1649

omit g in
@[reducible] noncomputable def ec27162_8072_1_2310 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1649

omit g in
@[reducible] noncomputable def ec27162_8072_1_2311 :
    Nat :=
  Nat.mul (nat_lit 4) ec27162_8072_1_2301

omit g in
@[reducible] noncomputable def ec27162_8072_1_2314 :
    Nat :=
  Nat.mul (nat_lit 100) ec27162_8072_1_2309

omit g in
@[reducible] noncomputable def ec27162_8072_1_2316 :
    Nat :=
  ec27162_8072_1_1724 ec27162_8072_1_1674

omit g in
@[reducible] noncomputable def ec27162_8072_1_2317 :
    Nat :=
  ec27162_8072_1_1718 ec27162_8072_1_1674

omit g in
@[reducible] noncomputable def ec27162_8072_1_2322 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27162_8072_1_2317

omit g in
@[reducible] noncomputable def ec27162_8072_1_2389 :
    Nat :=
  Nat.add ec27162_8072_1_1853 ec27162_8072_1_1775

omit g in
@[reducible] noncomputable def ec27162_8072_1_2390 :
    Nat :=
  Nat.add ec27162_8072_1_1782 ec27162_8072_1_1864

omit g in
@[reducible] noncomputable def ec27162_8072_1_2411 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 435711)) ec27162_8072_1_2389

omit g in
@[reducible] noncomputable def ec27162_8072_1_2437 :
    Nat :=
  Nat.add ec27162_8072_1_1784 ec27162_8072_1_1995

omit g in
@[reducible] noncomputable def ec27162_8072_1_2442 :
    Nat :=
  Nat.add ec27162_8072_1_1961 ec27162_8072_1_1844

omit g in
@[reducible] noncomputable def ec27162_8072_1_2445 :
    Nat :=
  ec27162_8072_1_1 ec27162_8072_1_2437

omit g in
@[reducible] noncomputable def ec27162_8072_1_2449 :
    Nat :=
  Nat.add ec27162_8072_1_2024 ec27162_8072_1_1818

omit g in
@[reducible] noncomputable def ec27162_8072_1_2453 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2442

omit g in
@[reducible] noncomputable def ec27162_8072_1_2467 :
    Nat :=
  Nat.add ec27162_8072_1_2006 ec27162_8072_1_1921

omit g in
@[reducible] noncomputable def ec27162_8072_1_2469 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199)) ec27162_8072_1_2449

omit g in
@[reducible] noncomputable def ec27162_8072_1_2484 :
    Nat :=
  ec27162_8072_1_1 ec27162_8072_1_2467

omit g in
@[reducible] noncomputable def ec27162_8072_1_2492 :
    Nat :=
  Nat.add ec27162_8072_1_2086 ec27162_8072_1_1859

omit g in
@[reducible] noncomputable def ec27162_8072_1_2497 :
    Nat :=
  Nat.add ec27162_8072_1_1905 ec27162_8072_1_2089

omit g in
@[reducible] noncomputable def ec27162_8072_1_2501 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 51199)) ec27162_8072_1_2492

omit g in
@[reducible] noncomputable def ec27162_8072_1_2504 :
    Nat :=
  ec27162_8072_1_114 ec27162_8072_1_2497

omit g in
@[reducible] noncomputable def ec27162_8072_1_2511 :
    Nat :=
  Nat.add ec27162_8072_1_2049 ec27162_8072_1_2042

omit g in
@[reducible] noncomputable def ec27162_8072_1_2516 :
    Nat :=
  Nat.add ec27162_8072_1_2244 ec27162_8072_1_1778

omit g in
@[reducible] noncomputable def ec27162_8072_1_2521 :
    Nat :=
  Nat.add ec27162_8072_1_2050 ec27162_8072_1_2095

omit g in
@[reducible] noncomputable def ec27162_8072_1_2536 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2516

omit g in
@[reducible] noncomputable def ec27162_8072_1_2538 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2521

omit g in
@[reducible] noncomputable def ec27162_8072_1_2548 :
    Nat :=
  Nat.add ec27162_8072_1_2090 ec27162_8072_1_2108

omit g in
@[reducible] noncomputable def ec27162_8072_1_2551 :
    Nat :=
  Nat.add ec27162_8072_1_2310 ec27162_8072_1_1779

omit g in
@[reducible] noncomputable def ec27162_8072_1_2553 :
    Nat :=
  ec27162_8072_1_114 ec27162_8072_1_2548

omit g in
@[reducible] noncomputable def ec27162_8072_1_2563 :
    Nat :=
  Nat.add ec27162_8072_1_2130 ec27162_8072_1_2168

omit g in
@[reducible] noncomputable def ec27162_8072_1_2564 :
    Nat :=
  Nat.add ec27162_8072_1_2157 ec27162_8072_1_2131

omit g in
@[reducible] noncomputable def ec27162_8072_1_2567 :
    Nat :=
  Nat.add ec27162_8072_1_2133 ec27162_8072_1_2187

omit g in
@[reducible] noncomputable def ec27162_8072_1_2568 :
    Nat :=
  Nat.add ec27162_8072_1_2314 ec27162_8072_1_1921

omit g in
@[reducible] noncomputable def ec27162_8072_1_2572 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4259839)) ec27162_8072_1_2563

omit g in
@[reducible] noncomputable def ec27162_8072_1_2574 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2564

omit g in
@[reducible] noncomputable def ec27162_8072_1_2579 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2567

omit g in
@[reducible] noncomputable def ec27162_8072_1_2594 :
    Nat :=
  Nat.add ec27162_8072_1_2201 ec27162_8072_1_2214

omit g in
@[reducible] noncomputable def ec27162_8072_1_2600 :
    Nat :=
  Nat.add ec27162_8072_1_1839 ec27162_8072_1_2411

omit g in
@[reducible] noncomputable def ec27162_8072_1_2601 :
    Nat :=
  Nat.add ec27162_8072_1_2297 ec27162_8072_1_2168

omit g in
@[reducible] noncomputable def ec27162_8072_1_2610 :
    Nat :=
  Nat.add ec27162_8072_1_2311 ec27162_8072_1_2168

omit g in
@[reducible] noncomputable def ec27162_8072_1_2611 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 655359)) ec27162_8072_1_2601

omit g in
@[reducible] noncomputable def ec27162_8072_1_2615 :
    Nat :=
  Nat.add ec27162_8072_1_2217 ec27162_8072_1_2283

omit g in
@[reducible] noncomputable def ec27162_8072_1_2617 :
    Nat :=
  Nat.add ec27162_8072_1_2232 ec27162_8072_1_2255

omit g in
@[reducible] noncomputable def ec27162_8072_1_2618 :
    Nat :=
  ec27162_8072_1_59 ec27162_8072_1_2610

omit g in
@[reducible] noncomputable def ec27162_8072_1_2620 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2615

omit g in
@[reducible] noncomputable def ec27162_8072_1_2627 :
    Nat :=
  Nat.add ec27162_8072_1_2256 ec27162_8072_1_2299

omit g in
@[reducible] noncomputable def ec27162_8072_1_2634 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2627

omit g in
@[reducible] noncomputable def ec27162_8072_1_2653 :
    Nat :=
  Nat.add ec27162_8072_1_1975 ec27162_8072_1_2511

omit g in
@[reducible] noncomputable def ec27162_8072_1_2655 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2653

omit g in
@[reducible] noncomputable def ec27162_8072_1_2659 :
    Nat :=
  Nat.add ec27162_8072_1_2390 ec27162_8072_1_2316

omit g in
@[reducible] noncomputable def ec27162_8072_1_2665 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2659

omit g in
@[reducible] noncomputable def ec27162_8072_1_2703 :
    Nat :=
  Nat.add ec27162_8072_1_2322 ec27162_8072_1_2551

omit g in
@[reducible] noncomputable def ec27162_8072_1_2704 :
    Nat :=
  Nat.add ec27162_8072_1_2183 ec27162_8072_1_2594

omit g in
@[reducible] noncomputable def ec27162_8072_1_2705 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2704

omit g in
@[reducible] noncomputable def ec27162_8072_1_2706 :
    Nat :=
  ec27162_8072_1_11 ec27162_8072_1_2703

omit g in
@[reducible] noncomputable def ec27162_8072_1_2713 :
    Nat :=
  Nat.add ec27162_8072_1_2206 ec27162_8072_1_2617

omit g in
@[reducible] noncomputable def ec27162_8072_1_2717 :
    Nat :=
  ec27162_8072_1_104 ec27162_8072_1_2713

omit g in
@[reducible] noncomputable def ec27162_8072_1_2724 :
    Nat :=
  Nat.add ec27162_8072_1_2469 ec27162_8072_1_2538

omit g in
@[reducible] noncomputable def ec27162_8072_1_2740 :
    Nat :=
  Nat.add ec27162_8072_1_2568 ec27162_8072_1_2453

omit g in
@[reducible] noncomputable def ec27162_8072_1_2742 :
    Nat :=
  Nat.add ec27162_8072_1_2504 ec27162_8072_1_2553

omit g in
@[reducible] noncomputable def ec27162_8072_1_2767 :
    Nat :=
  Nat.add ec27162_8072_1_2572 ec27162_8072_1_2618

omit g in
@[reducible] noncomputable def ec27162_8072_1_2768 :
    Nat :=
  Nat.add ec27162_8072_1_2574 ec27162_8072_1_2620

omit g in
@[reducible] noncomputable def ec27162_8072_1_2775 :
    Nat :=
  Nat.add ec27162_8072_1_2611 ec27162_8072_1_2600

omit g in
@[reducible] noncomputable def ec27162_8072_1_2781 :
    Nat :=
  Nat.add ec27162_8072_1_2665 ec27162_8072_1_2536

omit g in
@[reducible] noncomputable def ec27162_8072_1_2820 :
    Nat :=
  Nat.add ec27162_8072_1_2579 ec27162_8072_1_2705

omit g in
@[reducible] noncomputable def ec27162_8072_1_2822 :
    Nat :=
  Nat.add ec27162_8072_1_2484 ec27162_8072_1_2742

omit g in
@[reducible] noncomputable def ec27162_8072_1_2829 :
    Nat :=
  Nat.add ec27162_8072_1_2445 ec27162_8072_1_2768

omit g in
@[reducible] noncomputable def ec27162_8072_1_2832 :
    Nat :=
  Nat.add ec27162_8072_1_2634 ec27162_8072_1_2740

omit g in
@[reducible] noncomputable def ec27162_8072_1_2833 :
    Nat :=
  Nat.add ec27162_8072_1_2655 ec27162_8072_1_2724

omit g in
@[reducible] noncomputable def ec27162_8072_1_2865 :
    Nat :=
  Nat.add ec27162_8072_1_2501 ec27162_8072_1_2820

omit g in
@[reducible] noncomputable def ec27162_8072_1_2873 :
    Nat :=
  Nat.add ec27162_8072_1_2706 ec27162_8072_1_2767

omit g in
@[reducible] noncomputable def ec27162_8072_1_2876 :
    Nat :=
  Nat.add ec27162_8072_1_2717 ec27162_8072_1_2781

omit g in
@[reducible] noncomputable def ec27162_8072_1_2896 :
    Nat :=
  Nat.add ec27162_8072_1_2775 ec27162_8072_1_2822

omit g in
@[reducible] noncomputable def ec27162_8072_1_2908 :
    Nat :=
  Nat.add ec27162_8072_1_2829 ec27162_8072_1_2832

omit g in
@[reducible] noncomputable def ec27162_8072_1_2911 :
    Nat :=
  Nat.add ec27162_8072_1_2833 ec27162_8072_1_2865

omit g in
@[reducible] noncomputable def ec27162_8072_1_2934 :
    Nat :=
  Nat.add ec27162_8072_1_2876 ec27162_8072_1_2873

omit g in
@[reducible] noncomputable def ec27162_8072_1_2944 :
    Nat :=
  Nat.add ec27162_8072_1_2896 ec27162_8072_1_2908

omit g in
@[reducible] noncomputable def ec27162_8072_1_2956 :
    Nat :=
  Nat.add ec27162_8072_1_2911 ec27162_8072_1_2934

omit g in
theorem ec27162_8072_1_3135 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_8072_1_2920 A D κ H c B S) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_789 H c) ec27162_8072_1_376) ec27162_8072_1_2417 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_946 H c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_789 H c) ec27162_8072_1_376) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2116 ec27162_8072_1_2417) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2929 A D κ H c B S (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_946 H c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_789 H c) ec27162_8072_1_376) ec27162_8072_1_2116 ec27162_8072_1_2417 (ec27162_8072_1_3118 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3283 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2823 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2772 ec27162_8072_1_2823) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2772 ec27162_8072_1_2823 Bool.false Bool.false (ec27162_8072_1_3279 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3297 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2512 ec27162_8072_1_2739) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2512 ec27162_8072_1_2739 Bool.false Bool.false (ec27162_8072_1_3291 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3298 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2507 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2530 ec27162_8072_1_2507) (Bool.or Bool.false Bool.false) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2530 ec27162_8072_1_2507 Bool.false Bool.false (ec27162_8072_1_3293 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3308 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2649 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2685 ec27162_8072_1_2649) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2685 ec27162_8072_1_2649 Bool.false Bool.true (ec27162_8072_1_3306 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3330 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_1745 ec27162_8072_1_1781) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3329 A D κ H c B S (ec27162_8072_1_567 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3333 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 74)) ec27162_8072_1_2353) Bool.false :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2353 Bool.false (nat_lit 74) (ec27162_8072_1_3330 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3337 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_1762 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2378 ec27162_8072_1_1762) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2378 ec27162_8072_1_1762 Bool.false Bool.true (ec27162_8072_1_3333 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3351 :
    ∀ (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_946 H c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_789 H c) ec27162_8072_1_376) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2116 ec27162_8072_1_2417) Bool.true :=
  fun (A D κ H c B : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) ↦ ec27162_8072_1_3135 A D κ H c B S (ec27162_8072_1_3318 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3352 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2116 ec27162_8072_1_2417) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3351 A D κ H c B S ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_8072_1_789 H c)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_789 H c) (ec27162_8072_1_2104 A D κ H c B K g)))

omit g in
theorem ec27162_8072_1_3355 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.mul (Nat.succ (nat_lit 1228799)) ec27162_8072_1_2640) Bool.true :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2928 A D κ H c B S ec27162_8072_1_2640 Bool.true (nat_lit 1228799) (ec27162_8072_1_3352 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3383 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2378 ec27162_8072_1_1762) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3337 A D κ H c B K S g (ec27162_8072_1_3275 A D κ H c B S)

omit g in
theorem ec27162_8072_1_3389 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2685 ec27162_8072_1_2649) (Bool.or Bool.false Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_3308 A D κ H c B K S g (ec27162_8072_1_3355 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3395 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) ec27162_8072_1_2883 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_2920 A D κ H c B S) (Nat.add ec27162_8072_1_2878 ec27162_8072_1_2883) (Bool.or Bool.true Bool.true) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ ec27162_8072_1_2925 A D κ H c B S ec27162_8072_1_2878 ec27162_8072_1_2883 Bool.true Bool.true (ec27162_8072_1_3394 A D κ H c B K S g)

omit g in
theorem ec27162_8072_1_3451 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B)) → False :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 11413922895607785104400) ec27162_8072_1_963 (ec27162_8072_1_2707 H B) (Nat.add ec27162_8072_1_2664 ec27162_8072_1_2663) (ec27162_8072_1_3433 H B ec27162_8072_1_2664 ec27162_8072_1_2663 Bool.true Bool.true (ec27162_8072_1_3433 H B ec27162_8072_1_2358 ec27162_8072_1_2369 Bool.true Bool.true (ec27162_8072_1_3433 H B ec27162_8072_1_2189 ec27162_8072_1_1191 Bool.false Bool.true (ec27162_8072_1_3429 H B ec27162_8072_1_2158 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_3402 H B) (ec27162_8072_1_3419 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_3447 H B) ec27162_8072_1_1216) ec27162_8072_1_1328 ec27162_8072_1_1683 (ec27162_8072_1_3415 H B ec27162_8072_1_854 (ec27162_8072_1_3419 H B) (ec27162_8072_1_3436 H B) (ec27162_8072_1_3407 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_3402 H B) (ec27162_8072_1_3447 H B) ec27162_8072_1_1216 ec27162_8072_1_1151 ec27162_8072_1_1248 (ec27162_8072_1_3439 H B ec27162_8072_1_70 (ec27162_8072_1_3447 H B) ec27162_8072_1_719 (ec27162_8072_1_2959 H B)) (ec27162_8072_1_3399 H B ec27162_8072_1_1179 ec27162_8072_1_1208 (nat_lit 1) (ec27162_8072_1_3439 H B ec27162_8072_1_347 ec27162_8072_1_1179 (ec27162_8072_1_3420 H B) (ec27162_8072_1_3422 H B)))) (ec27162_8072_1_240 (ec27162_8072_1_3438 H B) (ec27162_8072_1_3396 H B) (ec27162_8072_1_3450 H B h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec27162_8072_1_350 (ec27162_8072_1_2428 H B) (Nat.add ec27162_8072_1_1465 ec27162_8072_1_1224) (ec27162_8072_1_3438 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec27162_8072_1_3396 H B)) (ec27162_8072_1_418 ec27162_8072_1_45) (Nat.mul (nat_lit 2) ec27162_8072_1_818) (ec27162_8072_1_3442 H B ec27162_8072_1_45 (ec27162_8072_1_3438 H B) ec27162_8072_1_759 (ec27162_8072_1_3437 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_3435 H B) (ec27162_8072_1_3396 H B) ec27162_8072_1_818 (nat_lit 2) (ec27162_8072_1_3428 H B ec27162_8072_1_207 (ec27162_8072_1_3396 H B) (ec27162_8072_1_2075 H B) (ec27162_8072_1_2476 H B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_3435 H B) ec27162_8072_1_1465 ec27162_8072_1_1224 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_3435 H B) (ec27162_8072_1_3438 H B) (ec27162_8072_1_3400 H B) ec27162_8072_1_707 ec27162_8072_1_1226 (ec27162_8072_1_3428 H B ec27162_8072_1_45 (ec27162_8072_1_3438 H B) ec27162_8072_1_759 (ec27162_8072_1_3437 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_3435 H B) ec27162_8072_1_276 (ec27162_8072_1_3396 H B) ec27162_8072_1_544 ec27162_8072_1_852 (ec27162_8072_1_3442 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec27162_8072_1_3441 H B)) (ec27162_8072_1_3397 H B)) (ec27162_8072_1_3409 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec27162_8072_1_3435 H B) ec27162_8072_1_276 (ec27162_8072_1_3396 H B) ec27162_8072_1_498 ec27162_8072_1_852 (ec27162_8072_1_3428 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec27162_8072_1_3441 H B)) (ec27162_8072_1_3397 H B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 43235552526336) ec27162_8072_1_193 (ec27162_8072_1_1842 H B) (Nat.add ec27162_8072_1_1122 ec27162_8072_1_764) ec27162_8072_1_276 (ec27162_8072_1_3396 H B) ec27162_8072_1_343 (ec27162_8072_1_258 ec27162_8072_1_113) (ec27162_8072_1_3410 H B) (ec27162_8072_1_3444 H B ec27162_8072_1_113 (ec27162_8072_1_3396 H B) ec27162_8072_1_699 (ec27162_8072_1_3403 H B)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_3401 H B) ec27162_8072_1_1122 ec27162_8072_1_764 Bool.true Bool.true (ec27162_8072_1_3440 H B ec27162_8072_1_392 (ec27162_8072_1_3396 H B) ec27162_8072_1_477 ec27162_8072_1_499 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_3401 H B) ec27162_8072_1_276 ec27162_8072_1_348 (nat_lit 10808888131583) (ec27162_8072_1_3444 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43235552526336)) (ec27162_8072_1_2624 H B))) (ec27162_8072_1_2003 H B ec27162_8072_1_113 (ec27162_8072_1_3396 H B) ec27162_8072_1_699 (ec27162_8072_1_3403 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 43235552526344) ec27162_8072_1_335 (ec27162_8072_1_2431 H B) (Nat.add ec27162_8072_1_1214 ec27162_8072_1_1475) ec27162_8072_1_392 (ec27162_8072_1_3396 H B) (Nat.mul (nat_lit 10808888131583) ec27162_8072_1_512) (ec27162_8072_1_442 ec27162_8072_1_175) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27162_8072_1_3416 H B) ec27162_8072_1_276 ec27162_8072_1_512 (nat_lit 10808888131583) (ec27162_8072_1_3408 H B)) (ec27162_8072_1_3443 H B ec27162_8072_1_175 (ec27162_8072_1_3396 H B) (ec27162_8072_1_3445 H B) (ec27162_8072_1_3431 H B)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_3416 H B) ec27162_8072_1_1214 ec27162_8072_1_1475 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_8072_1_3416 H B) ec27162_8072_1_421 (ec27162_8072_1_3438 H B) ec27162_8072_1_732 ec27162_8072_1_756 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_8072_1_3416 H B) ec27162_8072_1_276 ec27162_8072_1_508 (nat_lit 10808888131584) (ec27162_8072_1_3443 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43235552526344)) (ec27162_8072_1_2867 H B))) (ec27162_8072_1_3427 H B ec27162_8072_1_31 (ec27162_8072_1_3438 H B) ec27162_8072_1_723 (ec27162_8072_1_3404 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 43235556982788) ec27162_8072_1_365 (ec27162_8072_1_2494 H B) (Nat.add ec27162_8072_1_1308 ec27162_8072_1_1558) ec27162_8072_1_421 (ec27162_8072_1_3438 H B) (Nat.mul (nat_lit 10808888131584) ec27162_8072_1_531) (ec27162_8072_1_399 ec27162_8072_1_28) (ec27162_8072_1_3434 H B (nat_lit 10808888131584) (ec27162_8072_1_3426 H B)) (ec27162_8072_1_3423 H B ec27162_8072_1_28 (ec27162_8072_1_3438 H B) ec27162_8072_1_657 (ec27162_8072_1_3430 H B)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_8072_1_3406 H B) ec27162_8072_1_1308 ec27162_8072_1_1558 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_3406 H B) ec27162_8072_1_1264 Bool.true (nat_lit 65535) (ec27162_8072_1_3421 H B ec27162_8072_1_434 (ec27162_8072_1_3419 H B) ec27162_8072_1_634 ec27162_8072_1_872 (ec27162_8072_1_3405 H B ec27162_8072_1_276 ec27162_8072_1_448 (nat_lit 164930560) (ec27162_8072_1_3423 H B (nat_lit 1) ec27162_8072_1_276 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43235556982788)) (ec27162_8072_1_2877 H B))) (ec27162_8072_1_3412 H B ec27162_8072_1_190 (ec27162_8072_1_3419 H B) (ec27162_8072_1_3432 H B) (ec27162_8072_1_3418 H B)) (ec27162_8072_1_3380 A D κ H c B K g (ec27162_8072_1_833 H B (ec27162_8072_1_3419 H B) (ec27162_8072_1_3449 H B h))))) (ec27162_8072_1_3421 H B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec27162_8072_1_3419 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec27162_8072_1_3438 H B) ec27162_8072_1_376) ec27162_8072_1_984 ec27162_8072_1_1229 (ec27162_8072_1_3405 H B (ec27162_8072_1_3419 H B) ec27162_8072_1_874 (nat_lit 65536) (ec27162_8072_1_3423 H B ec27162_8072_1_190 (ec27162_8072_1_3419 H B) (ec27162_8072_1_3432 H B) (ec27162_8072_1_3418 H B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_3406 H B) (ec27162_8072_1_3438 H B) ec27162_8072_1_376 ec27162_8072_1_701 ec27162_8072_1_742 (ec27162_8072_1_3412 H B ec27162_8072_1_28 (ec27162_8072_1_3438 H B) ec27162_8072_1_657 (ec27162_8072_1_3430 H B)) (ec27162_8072_1_3434 H B (nat_lit 1048576) (ec27162_8072_1_3426 H B))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec27162_8072_1_3438 H B)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec27162_8072_1_3438 H B) (ec27162_8072_1_3450 H B h))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec27162_8072_1_3416 H B) (ec27162_8072_1_3438 H B) (ec27162_8072_1_3400 H B) ec27162_8072_1_689 ec27162_8072_1_1213 (ec27162_8072_1_3443 H B ec27162_8072_1_31 (ec27162_8072_1_3438 H B) ec27162_8072_1_723 (ec27162_8072_1_3404 H B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec27162_8072_1_3416 H B) ec27162_8072_1_276 (ec27162_8072_1_3396 H B) ec27162_8072_1_512 ec27162_8072_1_810 (ec27162_8072_1_3408 H B) (ec27162_8072_1_3427 H B ec27162_8072_1_175 (ec27162_8072_1_3396 H B) (ec27162_8072_1_3445 H B) (ec27162_8072_1_3431 H B))) (ec27162_8072_1_3409 H B))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27162_8072_1_3401 H B) ec27162_8072_1_539 Bool.true (nat_lit 10808888131581) (ec27162_8072_1_3440 H B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 (nat_lit 0) ec27162_8072_1_343 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_3401 H B)) (ec27162_8072_1_3410 H B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))) (ec27162_8072_1_3429 H B ec27162_8072_1_1154 Bool.true (nat_lit 2853480723901946265529) (ec27162_8072_1_3425 H B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27162_8072_1_276 (nat_lit 0) ec27162_8072_1_1047 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec27162_8072_1_3402 H B)) (ec27162_8072_1_3413 H B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec27162_8072_1_3433 H B ec27162_8072_1_1685 ec27162_8072_1_1885 Bool.true Bool.false (ec27162_8072_1_3425 H B ec27162_8072_1_1206 ec27162_8072_1_427 ec27162_8072_1_1242 ec27162_8072_1_1129 (ec27162_8072_1_2734 H B ec27162_8072_1_1179 ec27162_8072_1_1204 (nat_lit 100) (ec27162_8072_1_3415 H B ec27162_8072_1_347 ec27162_8072_1_1179 (ec27162_8072_1_3420 H B) (ec27162_8072_1_3422 H B))) (ec27162_8072_1_3399 H B ec27162_8072_1_276 ec27162_8072_1_1047 (nat_lit 70) (ec27162_8072_1_3413 H B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec27162_8072_1_3429 H B ec27162_8072_1_1823 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec27162_8072_1_3402 H B) (ec27162_8072_1_3414 H B) (ec27162_8072_1_3398 H B) ec27162_8072_1_1281 ec27162_8072_1_1249 (ec27162_8072_1_3415 H B ec27162_8072_1_703 (ec27162_8072_1_3414 H B) (ec27162_8072_1_2576 H B) (ec27162_8072_1_2903 H B)) (ec27162_8072_1_3439 H B ec27162_8072_1_455 (ec27162_8072_1_3398 H B) (ec27162_8072_1_3446 H B) (ec27162_8072_1_3424 H B)) (ec27162_8072_1_599 H B))))) (ec27162_8072_1_3047 H B (ec27162_8072_1_3433 H B ec27162_8072_1_1940 ec27162_8072_1_1654 Bool.true Bool.true (ec27162_8072_1_3429 H B ec27162_8072_1_1878 Bool.true (nat_lit 99) (ec27162_8072_1_3425 H B (ec27162_8072_1_3398 H B) (ec27162_8072_1_3419 H B) ec27162_8072_1_1254 ec27162_8072_1_1318 (ec27162_8072_1_3415 H B ec27162_8072_1_455 (ec27162_8072_1_3398 H B) (ec27162_8072_1_3446 H B) (ec27162_8072_1_3424 H B)) (ec27162_8072_1_3439 H B ec27162_8072_1_854 (ec27162_8072_1_3419 H B) (ec27162_8072_1_3436 H B) (ec27162_8072_1_3407 H B)) (ec27162_8072_1_3449 H B h))) (ec27162_8072_1_3382 A D κ H c B K g)))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec27162_8072_1_3452 :
    ∀ (A D κ H c B K : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B) :=
  fun (A D κ H c B K : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec27162_8072_1_1786 H B) (ec27162_8072_1_569 H B)) (ec27162_8072_1_3451 A D κ H c B K g)

omit g in
theorem ec27162_8072_1_4819 :
    ∀ (B T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 484) ec27162_8072_1_547 (ec27162_8072_1_4246 B T) ec27162_8072_1_212 (ec27162_8072_1_1616 B) :=
  fun (B T : Real) ↦ ec27162_8072_1_4424 B T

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

theorem ec73979_3284_1_1599 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) (ec73979_3284_1_510 g p) ec73979_3284_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1500 g p

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

theorem ec4053_686_1_856 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_554 g T) ec4053_686_1_404 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_554 g T) (Nat.add ec4053_686_1_344 ec4053_686_1_404) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_686_1_554 g T) ec4053_686_1_344 ec4053_686_1_404 Bool.false Bool.true (ec4053_686_1_854 g T hT)

theorem ec4053_686_1_863 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_554 g T) (Nat.add ec4053_686_1_344 ec4053_686_1_404) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_856 g T hT (ec4053_686_1_561 g T ec4053_686_1_381 Bool.true (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_686_1_554 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4053_686_1_357 g T)) (ec4053_686_1_351 g T ec4053_686_1_118) ec4053_686_1_264 ec4053_686_1_308 (ec4053_686_1_560 g T (ec4053_686_1_357 g T) ec4053_686_1_230 (nat_lit 65536) (ec4053_686_1_558 g T ec4053_686_1_47 (ec4053_686_1_357 g T) (ec4053_686_1_417 g T) (ec4053_686_1_557 g T))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4053_686_1_554 g T) (ec4053_686_1_343 g T) ec4053_686_1_118 ec4053_686_1_210 ec4053_686_1_179 (ec4053_686_1_555 g T ec4053_686_1_1 (ec4053_686_1_343 g T) ec4053_686_1_205 (ec4053_686_1_659 g T)) (ec4053_686_1_593 g T (nat_lit 1048576) (ec4053_686_1_689 g T))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec4053_686_1_343 g T)).2.1 (ec4053_686_1_394 g T))))

theorem ec4053_686_1_865 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT ec4053_686_1_128 (ec4053_686_1_343 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T) (Nat.add ec4053_686_1_344 ec4053_686_1_404) ec4053_686_1_128 (ec4053_686_1_343 g T) (Nat.mul (nat_lit 3303424) ec4053_686_1_134) (ec4053_686_1_117 ec4053_686_1_1) (ec4053_686_1_593 g T (nat_lit 3303424) (ec4053_686_1_689 g T)) (ec4053_686_1_558 g T ec4053_686_1_1 (ec4053_686_1_343 g T) ec4053_686_1_205 (ec4053_686_1_659 g T)) (nat_lit 31) (@Eq.refl.{1} Bool Bool.true) (ec4053_686_1_863 g T hT)

theorem ec4053_686_1_869 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_442 g T) (Nat.add ec4053_686_1_141 ec4053_686_1_139) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_447 g T ec4053_686_1_128 (ec4053_686_1_343 g T) ec4053_686_1_141 ec4053_686_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_686_1_442 g T) ec4053_686_1_81 ec4053_686_1_107 (nat_lit 3303424) (ec4053_686_1_441 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213700)) (ec4053_686_1_617 g T))) (ec4053_686_1_443 g T ec4053_686_1_4 (ec4053_686_1_343 g T) ec4053_686_1_177 (ec4053_686_1_440 g T)) (ec4053_686_1_865 g T hT)

theorem ec4053_686_1_871 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_442 g T) ec4053_686_1_218 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_442 g T) (Nat.add ec4053_686_1_279 ec4053_686_1_218) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_686_1_442 g T) ec4053_686_1_279 ec4053_686_1_218 Bool.true Bool.true (ec4053_686_1_869 g T hT)

theorem ec4053_686_1_872 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_442 g T) (Nat.add ec4053_686_1_279 ec4053_686_1_218) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_871 g T hT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_686_1_442 g T) ec4053_686_1_155 Bool.true (nat_lit 3303422) (ec4053_686_1_447 g T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_81 (nat_lit 0) ec4053_686_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4053_686_1_442 g T)) (ec4053_686_1_646 g T) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec4053_686_1_873 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE ec4053_686_1_81 (ec4053_686_1_343 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T) (Nat.add ec4053_686_1_279 ec4053_686_1_218) ec4053_686_1_81 (ec4053_686_1_343 g T) ec4053_686_1_90 (ec4053_686_1_76 ec4053_686_1_4) (ec4053_686_1_646 g T) (ec4053_686_1_441 g T ec4053_686_1_4 (ec4053_686_1_343 g T) ec4053_686_1_177 (ec4053_686_1_440 g T)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec4053_686_1_872 g T hT)

theorem ec4053_686_1_878 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_583 g T) (Nat.add ec4053_686_1_135 ec4053_686_1_208) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_686_1_583 g T) ec4053_686_1_81 (ec4053_686_1_343 g T) ec4053_686_1_135 ec4053_686_1_208 (ec4053_686_1_582 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4053_686_1_682 g T)) (ec4053_686_1_684 g T) (ec4053_686_1_873 g T hT)

theorem ec4053_686_1_879 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_583 g T) (Nat.add ec4053_686_1_366 ec4053_686_1_297) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_686_1_583 g T) ec4053_686_1_366 ec4053_686_1_297 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4053_686_1_583 g T) (ec4053_686_1_405 g T) (ec4053_686_1_372 g T) ec4053_686_1_233 ec4053_686_1_294 (ec4053_686_1_582 g T ec4053_686_1_52 (ec4053_686_1_405 g T) (ec4053_686_1_415 g T) (ec4053_686_1_578 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4053_686_1_583 g T) (ec4053_686_1_343 g T) ec4053_686_1_81 ec4053_686_1_208 ec4053_686_1_153 (ec4053_686_1_684 g T) (ec4053_686_1_579 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4053_686_1_682 g T))) (ec4053_686_1_377 g T)) (ec4053_686_1_878 g T hT)

theorem ec4053_686_1_881 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec4053_686_1_405 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4053_686_1_343 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T) (Nat.add ec4053_686_1_366 ec4053_686_1_297) (ec4053_686_1_405 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4053_686_1_343 g T)) (ec4053_686_1_116 ec4053_686_1_52) (Nat.mul (nat_lit 2) ec4053_686_1_176) (ec4053_686_1_579 g T ec4053_686_1_52 (ec4053_686_1_405 g T) (ec4053_686_1_415 g T) (ec4053_686_1_578 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_686_1_583 g T) (ec4053_686_1_343 g T) ec4053_686_1_176 (nat_lit 2) (ec4053_686_1_582 g T ec4053_686_1_6 (ec4053_686_1_343 g T) ec4053_686_1_171 (ec4053_686_1_664 g T))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec4053_686_1_879 g T hT)

theorem ec4053_686_1_894 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec4053_686_1_405 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec4053_686_1_343 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec4053_686_1_405 g T) (ec4053_686_1_343 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T) (Nat.add ec4053_686_1_238 ec4053_686_1_421) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_686_1_405 g T) (nat_lit 0) (ec4053_686_1_123 ec4053_686_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4053_686_1_585 g T)) (ec4053_686_1_587 g T ec4053_686_1_54 (ec4053_686_1_405 g T) (ec4053_686_1_413 g T) (ec4053_686_1_581 g T)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4053_686_1_588 g T ec4053_686_1_238 ec4053_686_1_421 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_686_1_585 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_686_1_343 g T) (nat_lit 0) ec4053_686_1_197 (ec4053_686_1_589 g T) (ec4053_686_1_584 g T ec4053_686_1_18 (ec4053_686_1_343 g T) ec4053_686_1_186 (ec4053_686_1_665 g T)) (ec4053_686_1_394 g T)) (ec4053_686_1_588 g T ec4053_686_1_207 ec4053_686_1_365 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_686_1_585 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_81 (nat_lit 0) ec4053_686_1_158 (ec4053_686_1_589 g T) (ec4053_686_1_584 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec4053_686_1_683 g T)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4053_686_1_585 g T) (ec4053_686_1_372 g T) (ec4053_686_1_405 g T) ec4053_686_1_302 ec4053_686_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4053_686_1_585 g T) (ec4053_686_1_343 g T) ec4053_686_1_81 ec4053_686_1_190 ec4053_686_1_146 (ec4053_686_1_587 g T ec4053_686_1_18 (ec4053_686_1_343 g T) ec4053_686_1_186 (ec4053_686_1_665 g T)) (ec4053_686_1_587 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec4053_686_1_683 g T))) (ec4053_686_1_584 g T ec4053_686_1_54 (ec4053_686_1_405 g T) (ec4053_686_1_413 g T) (ec4053_686_1_581 g T)) (ec4053_686_1_377 g T))))) (ec4053_686_1_881 g T hT)

theorem ec4053_686_1_940 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_494 ec4053_686_1_611) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_920 g T (ec4053_686_1_894 g T hT)

theorem ec4053_686_1_941 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_640) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_709 g T ec4053_686_1_640 Bool.false (nat_lit 63) (ec4053_686_1_940 g T hT)

theorem ec4053_686_1_960 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → Not (@LE.le.{0} Real Real.instLE (ec4053_686_1_405 g T) (ec4053_686_1_454 g T)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (h : Not (@LE.le.{0} Real Real.instLE (ec4053_686_1_405 g T) (ec4053_686_1_454 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) (Nat.add ec4053_686_1_720 ec4053_686_1_731) (ec4053_686_1_954 g T (ec4053_686_1_951 g T (ec4053_686_1_942 g T hT (ec4053_686_1_926 g T hT (ec4053_686_1_714 g T ec4053_686_1_614 ec4053_686_1_643 Bool.true Bool.false (ec4053_686_1_709 g T ec4053_686_1_610 Bool.true (nat_lit 63) (ec4053_686_1_874 g T (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec4053_686_1_958 g T) (ec4053_686_1_955 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec4053_686_1_955 g T) (ec4053_686_1_958 g T) h) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec4053_686_1_959 g T)).1 (ec4053_686_1_727 g) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_686_1_956 g T) (ec4053_686_1_959 g T) ((ec4053_686_1_80 T (ec4053_686_1_312 g)).1 (ec4053_686_1_654 T hT) (ec4053_686_1_728 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec4053_686_1_959 g T) (ec4053_686_1_956 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec4053_686_1_36 T) (ec4053_686_1_370 g) (ec4053_686_1_312 g) (ec4053_686_1_959 g T) (ec4053_686_1_956 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec4053_686_1_172 T (ec4053_686_1_370 g)) (ec4053_686_1_959 g T) (ec4053_686_1_957 g T) (ec4053_686_1_67 T (ec4053_686_1_370 g) (ec4053_686_1_272 T) (ec4053_686_1_426 g) (ec4053_686_1_957 g T) (ec4053_686_1_60 T) (ec4053_686_1_373 g) (ec4053_686_1_178 T (ec4053_686_1_426 g) (ec4053_686_1_426 g) (ec4053_686_1_431 g))) (ec4053_686_1_674 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec4053_686_1_956 g T)) (ec4053_686_1_564 g)))))))) (ec4053_686_1_941 g T hT)))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec4053_686_1_961 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec4053_686_1_405 g T) (ec4053_686_1_454 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec4053_686_1_405 g T) (ec4053_686_1_454 g T)) (ec4053_686_1_960 g T hT)

theorem ec4053_686_1_962 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec4053_686_1_87 (ec4053_686_1_252 g T a) ec4053_686_1_81) (ec4053_686_1_313 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @ec4053_686_1_348 g T a (ec4053_686_1_405 g T) (ec4053_686_1_313 g T) (@add_le_add.{0} Real Real.instAdd Real.instPreorder ec4053_686_1_51 (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec4053_686_1_252 g T a) (ec4053_686_1_343 g T) ec4053_686_1_81 ec4053_686_1_81 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.L_bound g T hT a) (@le_rfl.{0} Real Real.instPreorder ec4053_686_1_81)) (ec4053_686_1_961 g T hT)

theorem ec4053_686_1_963 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec4053_686_1_313 g T) (ec4053_686_1_535 g T) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec4053_686_1_87 (ec4053_686_1_252 g T a) ec4053_686_1_81) (ec4053_686_1_535 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @ec4053_686_1_348 g T a (ec4053_686_1_313 g T) (ec4053_686_1_535 g T) (ec4053_686_1_962 g T hT a)

theorem ec4053_686_1_964 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec4053_686_1_87 (ec4053_686_1_252 g T a) ec4053_686_1_81) (ec4053_686_1_535 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec4053_686_1_963 g T hT a (@mul_le_mul.{0} Real Real.instMul (@MulZeroClass.toZero.{0} Real ec4053_686_1_24) Real.instPreorder (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec4053_686_1_303 g) (ec4053_686_1_253 g T) (ec4053_686_1_401 g T) ec4053_686_1_49 (@IsOrderedRing.toMulPosMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing) (@Nat.le_ceil.{0} Real Real.semiring Real.linearOrder ec4053_686_1_44 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@LT.lt.le.{0} Real (@PartialOrder.toPreorder.{0} Real ec4053_686_1_162) (ec4053_686_1_253 g T) (ec4053_686_1_37 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec4053_686_1_173 (@Nat.floor.{0} Real Real.semiring ec4053_686_1_162 ec4053_686_1_44 (ec4053_686_1_253 g T))) (ec4053_686_1_14 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec4053_686_1_88)))) (@Nat.lt_floor_add_one.{0} Real Real.semiring Real.linearOrder ec4053_686_1_44 (ec4053_686_1_253 g T))) (@mul_nonneg.{0} Real ec4053_686_1_24 (ec4053_686_1_8 g) (ec4053_686_1_36 T) Real.instPreorder ec4053_686_1_49 (@LT.lt.le.{0} Real Real.instPreorder ec4053_686_1_71 (ec4053_686_1_8 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rho_pos g)) (@le_of_lt.{0} Real ec4053_686_1_20 ec4053_686_1_71 (ec4053_686_1_36 T) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec4053_686_1_20) (ec4053_686_1_5 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real ec4053_686_1_103))))) (ec4053_686_1_167 T)) (@LT.lt.{0} Nat instLTNat ec4053_686_1_45 T) (@Nat.cast_pos'.{0} Real ec4053_686_1_41 Real.partialOrder ec4053_686_1_51 Real.instZeroLEOneClass (@NeZero.charZero_one.{0} Real ec4053_686_1_41 ec4053_686_1_199) T) hT))) (@Nat.cast_nonneg'.{0} Real ec4053_686_1_41 Real.partialOrder ec4053_686_1_51 Real.instZeroLEOneClass (ec4053_686_1_202 g)))

theorem ec4053_686_1_965 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real ec4053_686_1_20) (ec4053_686_1_356 g T a) (ec4053_686_1_403 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec4053_686_1_20) (ec4053_686_1_356 g T a) (ec4053_686_1_403 g T)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec4053_686_1_20) (ec4053_686_1_429 g T a) (ec4053_686_1_535 g T)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec4053_686_1_20) (ec4053_686_1_356 g T a) (ec4053_686_1_403 g T)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec4053_686_1_20) (ec4053_686_1_429 g T a) (ec4053_686_1_535 g T))) (@congr.{1, 1} Real Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec4053_686_1_20) (ec4053_686_1_356 g T a)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec4053_686_1_20) (ec4053_686_1_429 g T a)) (ec4053_686_1_403 g T) (ec4053_686_1_535 g T) (@ec4053_686_1_35 (ec4053_686_1_356 g T a) (ec4053_686_1_429 g T a) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec4053_686_1_20)) (@Eq.trans.{1} Real (ec4053_686_1_356 g T a) (ec4053_686_1_376 g T a ec4053_686_1_251) (ec4053_686_1_429 g T a) (ec4053_686_1_102 (ec4053_686_1_168 g T a) ec4053_686_1_63) (ec4053_686_1_342 (ec4053_686_1_376 g T a) ec4053_686_1_91))) (@Eq.trans.{1} Real (ec4053_686_1_173 (ec4053_686_1_361 g T)) (ec4053_686_1_371 g (ec4053_686_1_324 g T)) (ec4053_686_1_535 g T) (@Nat.cast_mul.{0} Real ec4053_686_1_19 (ec4053_686_1_202 g) (ec4053_686_1_268 g T)) (@ec4053_686_1_12 (ec4053_686_1_324 g T) (ec4053_686_1_401 g T) (ec4053_686_1_371 g) (@Eq.trans.{1} Real (ec4053_686_1_145 (ec4053_686_1_268 g T)) (ec4053_686_1_339 g T ec4053_686_1_251) (ec4053_686_1_401 g T) (ec4053_686_1_102 (ec4053_686_1_7 g T) ec4053_686_1_63) (ec4053_686_1_342 (ec4053_686_1_339 g T) ec4053_686_1_91)))))) (ec4053_686_1_964 g T hT a)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma aspect_degree (T : ℕ) (hT : 0 < T) (a : Bool) :
    g.plan.L T (g.depth T) a + 1 ≤ ⌈g.R⌉₊ * (g.shallow T + 1) := by
  exact (@Iff.mp (@LE.le Real (@Preorder.toLE Real ec4053_686_1_20) (ec4053_686_1_356 g T a) (ec4053_686_1_403 g T)) (@LE.le Nat instLENat (ec4053_686_1_307 g T a) (ec4053_686_1_361 g T)) (@ec4053_686_1_318 (ec4053_686_1_307 g T a) (ec4053_686_1_361 g T)) (ec4053_686_1_965 g T hT a))

theorem ec4053_1551_1_1179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1134 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @id.{0} (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1134 g T)) (@Eq.mpr.{0} (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1134 g T)) (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1134 g T)) ((by (try delta OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row); exact (@ec4053_1551_1_29 (@Fintype.card.{0} (@Sigma.{0, 0} Bool fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1122 g T a)) (ec4053_1551_1_1151 g T)) (ec4053_1551_1_1150 g T) (fun (_a : Nat) ↦ @LE.le.{0} Nat instLENat _a (ec4053_1551_1_1134 g T)) (@Fintype.card_sigma.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1122 g T a)) Bool.fintype (ec4053_1551_1_1131 g T))))) (@Eq.mpr.{0} (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1134 g T)) (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1139 g T)) ((by (try delta instMulNat); exact (@ec4053_1551_1_29 (ec4053_1551_1_217 (ec4053_1551_1_348 (ec4053_1551_1_506 g)) (ec4053_1551_1_1129 g T)) (ec4053_1551_1_1139 g T) (fun (_a : Nat) ↦ @LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) _a) (@mul_assoc.{0} Nat Nat.instSemigroup ec4053_1551_1_3 (ec4053_1551_1_506 g) (ec4053_1551_1_1129 g T))))) (@Eq.mpr.{0} (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1139 g T)) (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1141 g T)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1139 g T)) (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1141 g T))) (@ec4053_1551_1_29 (ec4053_1551_1_1139 g T) (ec4053_1551_1_1141 g T) (fun (_a : Nat) ↦ @LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) _a) (@Eq.symm.{1} Nat (ec4053_1551_1_1141 g T) (ec4053_1551_1_1139 g T) (@smul_eq_mul.{0} Nat ec4053_1551_1_20 ec4053_1551_1_3 (ec4053_1551_1_1135 g T))))) (@Eq.mpr.{0} (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1141 g T)) (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_355 ec4053_1551_1_63 (ec4053_1551_1_1135 g T))) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1141 g T)) (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_355 ec4053_1551_1_63 (ec4053_1551_1_1135 g T)))) (@ec4053_1551_1_111 ec4053_1551_1_63 (fun (_a : Nat) ↦ @LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_355 _a (ec4053_1551_1_1135 g T))) (@Eq.symm.{1} Nat ec4053_1551_1_63 ec4053_1551_1_3 (@Finset.card_univ.{0} Bool Bool.fintype)))) (@Eq.mpr.{0} (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_355 ec4053_1551_1_63 (ec4053_1551_1_1135 g T))) (@LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) (ec4053_1551_1_1140 g T)) ((by (try delta instSMulOfMul); exact (@ec4053_1551_1_29 (ec4053_1551_1_1148 g T) (ec4053_1551_1_1140 g T) (fun (_a : Nat) ↦ @LE.le.{0} Nat instLENat (ec4053_1551_1_1150 g T) _a) (@Eq.symm.{1} Nat (ec4053_1551_1_1140 g T) (ec4053_1551_1_1148 g T) (@Finset.sum_const.{0, 0} Bool Nat ec4053_1551_1_25 Nat.instAddCommMonoid (ec4053_1551_1_1135 g T)))))) (@Finset.sum_le_sum.{0, 0} Bool Nat Nat.instAddCommMonoid Nat.instPreorder (ec4053_1551_1_1149 g T) (ec4053_1551_1_1137 g T) ec4053_1551_1_25 (@IsOrderedAddMonoid.toAddLeftMono.{0} Nat Nat.instAddCommMonoid Nat.instPreorder Nat.instIsOrderedAddMonoid) fun (a : Bool) (x : @Membership.mem.{0, 0} Bool (Finset.{0} Bool) (@SetLike.instMembership.{0, 0} (Finset.{0} Bool) Bool (@Finset.instSetLike.{0} Bool)) ec4053_1551_1_25 a) ↦ @OAI.NumberTheory.ABC.Rational.Probes.compare_card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g) (ec4053_1551_1_1122 g T a) (ec4053_1551_1_1109 g T) (ec4053_1551_1_344 g) (ec4053_1551_1_958 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.aspect_degree g T (ec4053_1551_1_1123 g T hT) a)))))))

theorem ec4053_1551_1_1224 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_1152 g T) (ec4053_1551_1_1142 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @ec4053_1551_1_36 (ec4053_1551_1_1152 g T) (ec4053_1551_1_1134 g T) (ec4053_1551_1_1142 g T) (ec4053_1551_1_1179 g T hT) (ec4053_1551_1_1220 g T hT)

theorem ec4053_1551_1_1225 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T)) → And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1142 g T)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @And.intro (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1142 g T)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T))) (ec4053_1551_1_1224 g T hT)

theorem ec4053_1551_1_1226 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ ec4053_1551_1_1223 g T hT (@LE.le.trans.{0} Real Real.instPreorder (Real.log (ec4053_1551_1_1154 g T)) (ec4053_1551_1_1145 g T) (ec4053_1551_1_1144 g T) (@Real.log_le_log (ec4053_1551_1_1154 g T) (ec4053_1551_1_1138 g T) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec4053_1551_1_43) ec4053_1551_1_275 (ec4053_1551_1_1154 g T)) (@LT.lt.{0} Nat instLTNat ec4053_1551_1_74 (ec4053_1551_1_1152 g T)) (@ec4053_1551_1_112 (ec4053_1551_1_1152 g T)) (@Fintype.card_pos.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (ec4053_1551_1_1151 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.row_nonempty g T))) (@Iff.mpr (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec4053_1551_1_43) (ec4053_1551_1_233 (ec4053_1551_1_1152 g T)) (ec4053_1551_1_1138 g T)) (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1134 g T)) (@Nat.cast_le.{0} Real ec4053_1551_1_89 Real.partialOrder ec4053_1551_1_84 Real.instZeroLEOneClass ec4053_1551_1_317 (ec4053_1551_1_1152 g T) (ec4053_1551_1_1134 g T)) (ec4053_1551_1_1179 g T hT))) (@Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec4053_1551_1_1145 g T) (ec4053_1551_1_1144 g T)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (Real.log (ec4053_1551_1_1143 g T)) (ec4053_1551_1_1144 g T)) ((by (try delta AddGroupWithOne.toAddMonoidWithOne Ring.toAddGroupWithOne Real.instRing); exact (@ec4053_1551_1_15 (ec4053_1551_1_295 (ec4053_1551_1_1134 g T)) (ec4053_1551_1_1143 g T) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (Real.log _a) (ec4053_1551_1_1144 g T)) (ec4053_1551_1_75 (ec4053_1551_1_569 g) (ec4053_1551_1_1129 g T))))) (@Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (Real.log (ec4053_1551_1_1143 g T)) (ec4053_1551_1_1144 g T)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec4053_1551_1_1146 g T) (ec4053_1551_1_1144 g T)) ((by (try delta Distrib.toMul NonUnitalNonAssocSemiring.toDistrib NonAssocSemiring.toNonUnitalNonAssocSemiring); exact (@ec4053_1551_1_15 (Real.log (ec4053_1551_1_135 (ec4053_1551_1_629 g) (ec4053_1551_1_1132 g T))) (ec4053_1551_1_1146 g T) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) _a (ec4053_1551_1_1144 g T)) (@Real.log_mul (ec4053_1551_1_629 g) (ec4053_1551_1_1132 g T) (@ec4053_1551_1_80 (ec4053_1551_1_629 g) ec4053_1551_1_118 (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec4053_1551_1_43) (ec4053_1551_1_8 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec4053_1551_1_89)))))) (ec4053_1551_1_233 (ec4053_1551_1_569 g))) (@LT.lt.{0} Nat instLTNat ec4053_1551_1_74 (ec4053_1551_1_569 g)) (@ec4053_1551_1_534 (ec4053_1551_1_569 g)) (ec4053_1551_1_542 g (@PartialOrder.toPreorder.{0} Nat ec4053_1551_1_55) ec4053_1551_1_41 ec4053_1551_1_101 (@ec4053_1551_1_77 ec4053_1551_1_55 (ec4053_1551_1_344 g) (@ec4053_1551_1_30 ec4053_1551_1_55 Nat.instIsStrictOrderedRing) (@ec4053_1551_1_1 ec4053_1551_1_55 Nat.instIsStrictOrderedRing) (ec4053_1551_1_958 g) (ec4053_1551_1_78 g))))) (@LT.lt.ne'.{0} Real ec4053_1551_1_43 (ec4053_1551_1_1132 g T) ec4053_1551_1_275 (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec4053_1551_1_43) ec4053_1551_1_275 (ec4053_1551_1_1132 g T)) (@LT.lt.{0} Nat instLTNat ec4053_1551_1_74 (ec4053_1551_1_1129 g T)) (@ec4053_1551_1_112 (ec4053_1551_1_1129 g T)) (@Fintype.card_pos.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (ec4053_1551_1_1125 g T) (@instNonemptyOfInhabited.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g T) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instInhabited.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1109 g T)))))))))) (@add_le_add.{0} Real Real.instAdd Real.instPreorder ec4053_1551_1_84 (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec4053_1551_1_638 g) (ec4053_1551_1_115 g) (ec4053_1551_1_1136 g T) (ec4053_1551_1_1133 g T) (ec4053_1551_1_1106 g) (@le_rfl.{0} Real Real.instPreorder (ec4053_1551_1_1136 g T))))))

theorem ec4053_1551_1_1227 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1142 g T)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ ec4053_1551_1_1225 g T hT (ec4053_1551_1_1226 g T hT)

theorem ec4053_1551_1_1229 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1111 g T)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1111 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @Eq.mpr.{0} (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1111 g T)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1111 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T)))) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1142 g T)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T)))) (@id.{0} (@Eq.{1} Prop (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1111 g T)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1111 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T)))) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1152 g T) (ec4053_1551_1_1142 g T)) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T))))) (@ec4053_1551_1_29 (ec4053_1551_1_1111 g T) (ec4053_1551_1_1142 g T) (fun (_a : Nat) ↦ And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1228 g T) _a) (And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) _a) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1228 g T))) (ec4053_1551_1_1144 g T)))) (@pow_succ'.{0} Nat Nat.instMonoid T (ec4053_1551_1_78 g)))) (ec4053_1551_1_1227 g T hT)

theorem ec4053_1551_1_1230 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Nat), @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) x) x → @Membership.mem.{0, 0} Nat (Set.{0} Nat) (@Set.instMembership.{0} Nat) (@Set.ofPred.{0} Nat fun (x : Nat) ↦ And (@LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g x) (@Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) a)) (fun (i : Bool) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) i) (ec4053_1551_1_65 g)) Bool.fintype)) (ec4053_1551_1_357 x (ec4053_1551_1_434 g))) (And (@LE.le.{0} Nat instLENat (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g x) (@ec4053_1551_1_2 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g x) (ec4053_1551_1_65 g))) (ec4053_1551_1_357 x (ec4053_1551_1_434 g))) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g x) (@Sigma.instFintype.{0, 0} Bool (fun (a : Bool) ↦ OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) a)) (fun (i : Bool) ↦ @ec4053_1551_1_2 g (ec4053_1551_1_105 g x (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g x) i) (ec4053_1551_1_65 g)) Bool.fintype)))) (ec4053_1551_1_389 g (Real.log (ec4053_1551_1_35 (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col g x) (@ec4053_1551_1_2 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow g x) (ec4053_1551_1_65 g))))))))) x) a :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (by (try delta Membership.mem Set Set.instMembership Set.ofPred); exact (ec4053_1551_1_1229 g))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


