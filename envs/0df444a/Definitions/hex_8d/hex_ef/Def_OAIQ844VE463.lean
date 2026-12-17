-- Prove2me | Definitions.hex_8d.hex_ef.Def_OAIQ844VE463
-- name    : OAIQ844VE463
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:09:21.155999+00:00
-- url     : https://prove2.me/theorems/8defc0bf-d4fa-5011-aecf-dd00f97b4c5e
-- title:
--   Definitions bundle OAIQ844VE463 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 67 declarations of OpenAI's Lean: 17 definitions and 50 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1343`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1392`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_1401`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_456`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_487`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_520`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_582`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_729`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_10641_1_739`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_49`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_58`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_66`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_7`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_93`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE452`, `OAIQ844VE453`, `OAIQ844VE454` and `OAIQ844VE455` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE472`, `OAIQ844VE473`, `OAIQ844VE474` and `OAIQ844VE476`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8a.hex_99.Def_OAIQ844VE452
import Definitions.hex_15.hex_d9.Def_OAIQ844VE453
import Definitions.hex_44.hex_a8.Def_OAIQ844VE454
import Definitions.hex_33.hex_0c.Def_OAIQ844VE455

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
theorem ec27162_8072_1_7743 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (θ : Int) (L : Nat) (T : Real), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real Real.instLE T B → @Eq.{1} Real (ec27162_8072_1_5570 A D κ H c S θ L) (ec27162_8072_1_5408 H T) → Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (θ : Int) (L : Nat) (T : Real) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) (hL : @LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (hi : @LE.le.{0} Real Real.instLE T B) ↦ @id.{0} (@Eq.{1} Real (ec27162_8072_1_5570 A D κ H c S θ L) (ec27162_8072_1_5408 H T) → Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K)) (ec27162_8072_1_7742 A D κ H c B K S g θ L T hθ hL lo hi)

omit g in
theorem ec27162_8072_1_7744 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (θ : Int) (L : Nat) (T : Real), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → @LE.le.{0} Real Real.instLE T B → @Eq.{1} Real (ec27162_8072_1_5269 A D κ H c S θ L) (ec27162_8072_1_5110 H T) → Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (θ : Int) (L : Nat) (T : Real) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) (hL : @LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (hi : @LE.le.{0} Real Real.instLE T B) (val : @Eq.{1} Real (ec27162_8072_1_5269 A D κ H c S θ L) (ec27162_8072_1_5110 H T)) ↦ ec27162_8072_1_7743 A D κ H c B K S g θ L T hθ hL lo hi val

omit g in
theorem ec27162_8072_1_7745 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (θ : Int) (L : Nat) (T : Real), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T → And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4967 A D κ H c S θ L) (ec27162_8072_1_4847 H T)) → Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (θ : Int) (L : Nat) (T : Real) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) (hL : @LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (lo : @LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (right : And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4967 A D κ H c S θ L) (ec27162_8072_1_4847 H T))) ↦ @And.casesOn.{0} (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_5269 A D κ H c S θ L) (ec27162_8072_1_5110 H T)) (fun (x : And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_5269 A D κ H c S θ L) (ec27162_8072_1_5110 H T))) ↦ Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K)) right (ec27162_8072_1_7744 A D κ H c B K S g θ L T hθ hL lo)

omit g in
theorem ec27162_8072_1_7746 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (θ : Int) (L : Nat) (T : Real), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → @LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K) → And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4650 A D κ H c S θ L) (ec27162_8072_1_4458 H T))) → Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (θ : Int) (L : Nat) (T : Real) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) (hL : @LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (right : And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4650 A D κ H c S θ L) (ec27162_8072_1_4458 H T)))) ↦ @And.casesOn.{0} (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4967 A D κ H c S θ L) (ec27162_8072_1_4847 H T))) (fun (x : And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4967 A D κ H c S θ L) (ec27162_8072_1_4847 H T)))) ↦ Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K)) right (ec27162_8072_1_7745 A D κ H c B K S g θ L T hθ hL)

omit g in
theorem ec27162_8072_1_7747 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (θ : Int) (L : Nat) (T : Real), @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ) → And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4239 A D κ H c S θ L) (ec27162_8072_1_4134 H T)))) → Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (θ : Int) (L : Nat) (T : Real) (hθ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) (right : And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4239 A D κ H c S θ L) (ec27162_8072_1_4134 H T))))) ↦ @And.casesOn.{0} (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4650 A D κ H c S θ L) (ec27162_8072_1_4458 H T)))) (fun (x : And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4650 A D κ H c S θ L) (ec27162_8072_1_4458 H T))))) ↦ Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K)) right (ec27162_8072_1_7746 A D κ H c B K S g θ L T hθ)

omit g in
theorem ec27162_8072_1_7748 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (θ : Int) (L : Nat) (T : Real), And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3726 H K) (ec27162_8072_1_3788 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_3956 A D κ H c S θ L) (Real.exp (ec27162_8072_1_342 T H)))))) → Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (θ : Int) (L : Nat) (T : Real) (h : And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3726 H K) (ec27162_8072_1_3788 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_3956 A D κ H c S θ L) (Real.exp (ec27162_8072_1_342 T H))))))) ↦ @And.casesOn.{0} (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4239 A D κ H c S θ L) (ec27162_8072_1_4134 H T))))) (fun (x : And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3984 H K) (ec27162_8072_1_3972 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_4239 A D κ H c S θ L) (ec27162_8072_1_4134 H T)))))) ↦ Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K)) h (ec27162_8072_1_7747 A D κ H c B K S g θ L T)

omit g in
theorem ec27162_8072_1_7749 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (θ : Int) (L : Nat), (@Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3575 H K) (ec27162_8072_1_3482 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_132 (ec27162_8072_1_74 (ec27162_8072_1_303 (ec27162_8072_1_773 θ L) (ec27162_8072_1_3650 A D κ H c S)))) (Real.exp (ec27162_8072_1_342 T H))))))) → Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (θ : Int) (L : Nat) (h : @Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3575 H K) (ec27162_8072_1_3482 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_132 (ec27162_8072_1_74 (ec27162_8072_1_303 (ec27162_8072_1_773 θ L) (ec27162_8072_1_3650 A D κ H c S)))) (Real.exp (ec27162_8072_1_342 T H))))))) ↦ @Exists.casesOn.{1} Real (fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3726 H K) (ec27162_8072_1_3788 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_3956 A D κ H c S θ L) (Real.exp (ec27162_8072_1_342 T H))))))) (fun (x : @Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3726 H K) (ec27162_8072_1_3788 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_3956 A D κ H c S θ L) (Real.exp (ec27162_8072_1_342 T H))))))) ↦ Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K)) h (ec27162_8072_1_7748 A D κ H c B K S g θ L)

omit g in
theorem ec27162_8072_1_7750 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K → ∀ (θ : Int), (@Exists.{1} Nat fun (L : Nat) ↦ @Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_788 H K) (ec27162_8072_1_1544 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_549 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_132 (ec27162_8072_1_74 (ec27162_8072_1_303 (ec27162_8072_1_773 θ L) (ec27162_8072_1_930 A D κ H c S)))) (Real.exp (ec27162_8072_1_342 T H))))))) → Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Setup A D κ H c B K) (θ : Int) (h : @Exists.{1} Nat fun (L : Nat) ↦ @Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_788 H K) (ec27162_8072_1_1544 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_549 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_132 (ec27162_8072_1_74 (ec27162_8072_1_303 (ec27162_8072_1_773 θ L) (ec27162_8072_1_930 A D κ H c S)))) (Real.exp (ec27162_8072_1_342 T H))))))) ↦ @Exists.casesOn.{1} Nat (fun (L : Nat) ↦ @Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3575 H K) (ec27162_8072_1_3482 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_132 (ec27162_8072_1_74 (ec27162_8072_1_303 (ec27162_8072_1_773 θ L) (ec27162_8072_1_3650 A D κ H c S)))) (Real.exp (ec27162_8072_1_342 T H))))))) (fun (x : @Exists.{1} Nat fun (L : Nat) ↦ @Exists.{1} Real fun (T : Real) ↦ And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder (ec27162_8072_1_3575 H K) (ec27162_8072_1_3482 H K)) (ec27162_8072_1_74 θ)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_86 L) (ec27162_8072_1_3621 B K)) (And (@LE.le.{0} Real Real.instLE (ec27162_8072_1_1322 B) T) (And (@LE.le.{0} Real Real.instLE T B) (@Eq.{1} Real (ec27162_8072_1_132 (ec27162_8072_1_74 (ec27162_8072_1_303 (ec27162_8072_1_773 θ L) (ec27162_8072_1_3650 A D κ H c S)))) (Real.exp (ec27162_8072_1_342 T H))))))) ↦ Nonempty.{1} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.Target A D κ H c S B K)) h (ec27162_8072_1_7749 A D κ H c B K S g θ)

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec27162_10641_1_456 :
    Nat :=
  ec27162_10641_1_299 ec27162_10641_1_247

omit g in
@[reducible] noncomputable def ec27162_10641_1_487 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_157

omit g in
@[reducible] noncomputable def ec27162_10641_1_520 :
    Nat :=
  ec27162_10641_1_383 ec27162_10641_1_224

omit g in
@[reducible] noncomputable def ec27162_10641_1_582 :
    Nat :=
  ec27162_10641_1_380 ec27162_10641_1_328

omit g in
@[reducible] noncomputable def ec27162_10641_1_729 :
    Nat :=
  Nat.add ec27162_10641_1_520 ec27162_10641_1_582

omit g in
@[reducible] noncomputable def ec27162_10641_1_739 :
    Nat :=
  ec27162_10641_1_10 ec27162_10641_1_729

omit g in
theorem ec27162_10641_1_909 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_148 d) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)

omit g in
theorem ec27162_10641_1_912 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) d t :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)

omit g in
theorem ec27162_10641_1_914 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)

omit g in
theorem ec27162_10641_1_915 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_148 d) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)

omit g in
theorem ec27162_10641_1_916 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27162_10641_1_158 d) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)

omit g in
theorem ec27162_10641_1_917 :
    ∀ (B K J : Real) (L d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_158 d) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)

omit g in
theorem ec27162_10641_1_919 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) (Nat.add k l) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_10641_1_918 B K J L)

omit g in
theorem ec27162_10641_1_920 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_911 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_911 B K J L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) (Nat.add k l) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec27162_10641_1_911 B K J L)

omit g in
theorem ec27162_10641_1_921 :
    ∀ (B K J : Real) (L : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec27162_10641_1_918 B K J L)

omit g in
theorem ec27162_10641_1_922 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_911 B K J L)

omit g in
theorem ec27162_10641_1_923 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27162_10641_1_918 B K J L)

omit g in
theorem ec27162_10641_1_1023 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_97 (ec27162_10641_1_838 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_912 B K J L ec27162_10641_1_97 (ec27162_10641_1_762 B J L) (ec27162_10641_1_838 B K J L) (ec27162_10641_1_914 B K J L)

omit g in
theorem ec27162_10641_1_1025 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)) (ec27162_10641_1_762 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_148 ec27162_10641_1_97) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_909 B K J L ec27162_10641_1_97 (ec27162_10641_1_762 B J L) (ec27162_10641_1_838 B K J L) (ec27162_10641_1_914 B K J L)

omit g in
theorem ec27162_10641_1_1031 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_74 (ec27162_10641_1_774 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_912 B K J L ec27162_10641_1_74 (ec27162_10641_1_413 K J) (ec27162_10641_1_774 B J L) (ec27162_10641_1_1023 B K J L)

omit g in
theorem ec27162_10641_1_1036 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_17 (ec27162_10641_1_477 B J) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_912 B K J L ec27162_10641_1_17 (ec27162_10641_1_665 B J L) (ec27162_10641_1_477 B J) (ec27162_10641_1_1031 B K J L)

omit g in
theorem ec27162_10641_1_1047 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)) (ec27162_10641_1_432 B J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_158 (nat_lit 1)) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_917 B K J L (nat_lit 1) (ec27162_10641_1_432 B J) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec27162_10641_1_1035 B K J L)

omit g in
theorem ec27162_10641_1_1288 :
    ∀ (B K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) ↦ ec27162_10641_1_889 B K J

omit g in
theorem ec27162_10641_1_1294 :
    ∀ (B K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_888 B K J) (Nat.mul (Nat.succ n) k) s :=
  fun (B K J : Real) ↦ ec27162_10641_1_893 B K J

omit g in
theorem ec27162_10641_1_1297 :
    ∀ (B K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910326400) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) ec27162_10641_1_282 (ec27162_10641_1_878 B K J) :=
  fun (B K J : Real) ↦ ec27162_10641_1_887 B K J

omit g in
theorem ec27162_10641_1_1331 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_922 B K J L

omit g in
theorem ec27162_10641_1_1332 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)) (ec27162_10641_1_762 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_148 ec27162_10641_1_97) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1025 B K J L

omit g in
theorem ec27162_10641_1_1333 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_74 (ec27162_10641_1_774 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1031 B K J L

omit g in
theorem ec27162_10641_1_1334 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_911 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_911 B K J L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) (Nat.add k l) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_920 B K J L

omit g in
@[reducible] noncomputable def ec27162_10641_1_1336 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_918 B K J L

omit g in
theorem ec27162_10641_1_1337 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_77 (ec27162_10641_1_770 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1030 B K J L

omit g in
theorem ec27162_10641_1_1338 :
    ∀ (B K J : Real) (L : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_921 B K J L

omit g in
theorem ec27162_10641_1_1339 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_97 (ec27162_10641_1_838 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1023 B K J L

omit g in
theorem ec27162_10641_1_1340 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_913 B K J L

omit g in
theorem ec27162_10641_1_1341 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) (Nat.add k l) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_919 B K J L

omit g in
@[reducible] noncomputable def ec27162_10641_1_1343 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_911 B K J L

omit g in
theorem ec27162_10641_1_1346 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_923 B K J L

omit g in
theorem ec27162_10641_1_1349 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_122 (ec27162_10641_1_837 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1024 B K J L

omit g in
theorem ec27162_10641_1_1350 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)) (ec27162_10641_1_432 B J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_158 (nat_lit 1)) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1047 B K J L

omit g in
theorem ec27162_10641_1_1386 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_911 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_911 B K J L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) (Nat.add k l) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1334 B K J L

omit g in
theorem ec27162_10641_1_1391 :
    ∀ (B K J : Real) (L : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) (Nat.add k l) Bool.true :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1341 B K J L

omit g in
@[reducible] noncomputable def ec27162_10641_1_1392 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1343 B K J L

omit g in
theorem ec27162_10641_1_1393 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L)) (ec27162_10641_1_762 B J L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_148 ec27162_10641_1_97) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1332 B K J L

omit g in
theorem ec27162_10641_1_1394 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1340 B K J L

omit g in
theorem ec27162_10641_1_1398 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_74 (ec27162_10641_1_774 B J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1333 B K J L

omit g in
theorem ec27162_10641_1_1399 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L) ec27162_10641_1_122 (ec27162_10641_1_837 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1349 B K J L

omit g in
theorem ec27162_10641_1_1400 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_911 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1331 B K J L

omit g in
@[reducible] noncomputable def ec27162_10641_1_1401 :
    Real → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1336 B K J L

omit g in
theorem ec27162_10641_1_1402 :
    ∀ (B K J : Real) (L : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec27162_10641_1_148 (ec27162_10641_1_905 B K J L) ec27162_10641_1_97 (ec27162_10641_1_838 B K J L) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1339 B K J L

omit g in
theorem ec27162_10641_1_1403 :
    ∀ (B K J : Real) (L : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec27162_10641_1_158 (ec27162_10641_1_906 B K J L)) (ec27162_10641_1_432 B J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27162_10641_1_158 (nat_lit 1)) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1350 B K J L

omit g in
theorem ec27162_10641_1_1404 :
    ∀ (B K J : Real) (L k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_10641_1_918 B K J L) (Nat.add k l) (Bool.or s t) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1346 B K J L

omit g in
theorem ec27162_10641_1_1405 :
    ∀ (B K J : Real) (L : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27162_10641_1_918 B K J L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K J : Real) (L : Nat) ↦ ec27162_10641_1_1338 B K J L

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4185_1_164

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_49 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_58 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_66 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_15 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_93 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_26 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_119 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_4452_1_15 (ec85815_4452_1_33 P C)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


