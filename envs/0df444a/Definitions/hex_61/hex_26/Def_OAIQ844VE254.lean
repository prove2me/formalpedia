-- Prove2me | Definitions.hex_61.hex_26.Def_OAIQ844VE254
-- name    : OAIQ844VE254
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:15:48.115701+00:00
-- url     : https://prove2.me/theorems/6126f90a-dee4-533d-a6cb-d9dad00878ca
-- title:
--   Definitions bundle OAIQ844VE254 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 519 declarations of OpenAI's Lean: 69 definitions and 450 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_231`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_246`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_247`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_250`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_258`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_278`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_279` and 29 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE239`, `OAIQ844VE240`, `OAIQ844VE241` and `OAIQ844VE243` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE268`, `OAIQ844VE270` and `OAIQ844VE271`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9e.hex_0d.Def_OAIQ844VE239
import Definitions.hex_07.hex_f7.Def_OAIQ844VE240
import Definitions.hex_3b.hex_7e.Def_OAIQ844VE241
import Definitions.hex_f9.hex_4f.Def_OAIQ844VE243

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

variable (T : ℕ)

theorem ec96553_3747_1_2831 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_671 (ec96553_3747_1_2481 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_671 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2481 g T a) (ec96553_3747_1_2821 g T a)

theorem ec96553_3747_1_2840 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_659 (ec96553_3747_1_2463 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_659 (ec96553_3747_1_462 g) (ec96553_3747_1_2463 g T a) (ec96553_3747_1_2831 g T a)

theorem ec96553_3747_1_2846 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_800 g T a) ec96553_3747_1_896 → @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1327 ec96553_3747_1_896) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a (ec96553_3747_1_557 g T a) (ec96553_3747_1_800 g T a) ec96553_3747_1_1327 ec96553_3747_1_896 (ec96553_3747_1_2577 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1310 (nat_lit 2) (ec96553_3747_1_2565 g T a ec96553_3747_1_671 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2481 g T a) (ec96553_3747_1_2821 g T a)))

theorem ec96553_3747_1_2851 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_947 g T) ec96553_3747_1_1485 → @Eq.{1} Real (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1526 ec96553_3747_1_1485) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a (ec96553_3747_1_762 g T) (ec96553_3747_1_947 g T) ec96553_3747_1_1526 ec96553_3747_1_1485 (ec96553_3747_1_2679 g T a ec96553_3747_1_793 (ec96553_3747_1_762 g T) (ec96553_3747_1_2634 g T a) (ec96553_3747_1_2815 g T a))

theorem ec96553_3747_1_2856 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_800 g T a))) (Nat.mul (nat_lit 2) ec96553_3747_1_903) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4695638036) ec96553_3747_1_727 (Nat.add (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec96553_3747_1_903) (ec96553_3747_1_744 ec96553_3747_1_697))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_800 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_800 g T a)) (ec96553_3747_1_744 ec96553_3747_1_697) (Nat.mul (nat_lit 2) ec96553_3747_1_903) (ec96553_3747_1_2569 g T a ec96553_3747_1_697 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2499 g T a) (ec96553_3747_1_2810 g T a))

theorem ec96553_3747_1_2859 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_91 g) ec96553_3747_1_1273 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1295 ec96553_3747_1_1273) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2574 g T a (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) ec96553_3747_1_1295 ec96553_3747_1_1273 (ec96553_3747_1_2565 g T a ec96553_3747_1_659 (ec96553_3747_1_462 g) (ec96553_3747_1_2463 g T a) (ec96553_3747_1_2831 g T a))

theorem ec96553_3747_1_2869 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_630) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_630 (ec96553_3747_1_91 g) (ec96553_3747_1_2455 g T a) (ec96553_3747_1_2840 g T a)

theorem ec96553_3747_1_2870 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_91 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_630) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_630 (ec96553_3747_1_91 g) (ec96553_3747_1_2455 g T a) (ec96553_3747_1_2840 g T a)

theorem ec96553_3747_1_2871 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_630 (ec96553_3747_1_2455 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_630 (ec96553_3747_1_91 g) (ec96553_3747_1_2455 g T a) (ec96553_3747_1_2840 g T a)

theorem ec96553_3747_1_2894 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) ec96553_3747_1_1157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1263 ec96553_3747_1_1157) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2575 g T a (ec96553_3747_1_91 g) (ec96553_3747_1_154 T) ec96553_3747_1_1263 ec96553_3747_1_1157 (ec96553_3747_1_2869 g T a)

theorem ec96553_3747_1_2903 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_541 g T a))) (Nat.mul (nat_lit 2) ec96553_3747_1_1508) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2687 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1508 (nat_lit 2) (ec96553_3747_1_2867 g T a)

theorem ec96553_3747_1_2907 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_610 (ec96553_3747_1_2445 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_610 (ec96553_3747_1_83 g) (ec96553_3747_1_2445 g T a) (ec96553_3747_1_2871 g T a)

theorem ec96553_3747_1_2908 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_610) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_610 (ec96553_3747_1_83 g) (ec96553_3747_1_2445 g T a) (ec96553_3747_1_2871 g T a)

theorem ec96553_3747_1_2909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_610) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_610 (ec96553_3747_1_83 g) (ec96553_3747_1_2445 g T a) (ec96553_3747_1_2871 g T a)

theorem ec96553_3747_1_2911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_217 ec96553_3747_1_936 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1497 ec96553_3747_1_936) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2685 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_217 ec96553_3747_1_1497 ec96553_3747_1_936 (ec96553_3747_1_2864 g T a)

theorem ec96553_3747_1_2940 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 100) ec96553_3747_1_1229) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2577 g T a (ec96553_3747_1_83 g) ec96553_3747_1_1229 (nat_lit 100) (ec96553_3747_1_2909 g T a)

theorem ec96553_3747_1_2941 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_85 ec96553_3747_1_1216 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1241 ec96553_3747_1_1216) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2576 g T a (ec96553_3747_1_83 g) ec96553_3747_1_85 ec96553_3747_1_1241 ec96553_3747_1_1216 (ec96553_3747_1_2908 g T a)

theorem ec96553_3747_1_2951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_600 (ec96553_3747_1_2436 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_600 ec96553_3747_1_85 (ec96553_3747_1_2436 g T a) (ec96553_3747_1_2907 g T a)

theorem ec96553_3747_1_2952 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_600) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_600 ec96553_3747_1_85 (ec96553_3747_1_2436 g T a) (ec96553_3747_1_2907 g T a)

theorem ec96553_3747_1_2953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) ec96553_3747_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_600) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_600 ec96553_3747_1_85 (ec96553_3747_1_2436 g T a) (ec96553_3747_1_2907 g T a)

theorem ec96553_3747_1_2954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_800 g T a) ec96553_3747_1_1393 → @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1513 ec96553_3747_1_1393) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a (ec96553_3747_1_557 g T a) (ec96553_3747_1_800 g T a) ec96553_3747_1_1513 ec96553_3747_1_1393 (ec96553_3747_1_2903 g T a)

theorem ec96553_3747_1_2964 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_462 g) ec96553_3747_1_1289 → @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1257 ec96553_3747_1_1289) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a (ec96553_3747_1_163 g) (ec96553_3747_1_462 g) ec96553_3747_1_1257 ec96553_3747_1_1289 (ec96553_3747_1_2940 g T a)

theorem ec96553_3747_1_2971 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_160 ec96553_3747_1_822 → @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1199 ec96553_3747_1_822) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2578 g T a ec96553_3747_1_85 ec96553_3747_1_160 ec96553_3747_1_1199 ec96553_3747_1_822 (ec96553_3747_1_2952 g T a)

theorem ec96553_3747_1_2975 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_1363 g T) ec96553_3747_1_1232 → @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1490 ec96553_3747_1_1232) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a (ec96553_3747_1_947 g T) (ec96553_3747_1_1363 g T) ec96553_3747_1_1490 ec96553_3747_1_1232 (ec96553_3747_1_2932 g T a)

theorem ec96553_3747_1_2981 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_583) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_583 (ec96553_3747_1_559 g) (ec96553_3747_1_2401 g T a) (ec96553_3747_1_2951 g T a)

theorem ec96553_3747_1_2982 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_559 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_583) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_583 (ec96553_3747_1_559 g) (ec96553_3747_1_2401 g T a) (ec96553_3747_1_2951 g T a)

theorem ec96553_3747_1_2983 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_583 (ec96553_3747_1_2401 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_583 (ec96553_3747_1_559 g) (ec96553_3747_1_2401 g T a) (ec96553_3747_1_2951 g T a)

theorem ec96553_3747_1_3001 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g))) ec96553_3747_1_1181 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_3747_1_2566 g T a) (ec96553_3747_1_559 g) ec96553_3747_1_1181 (ec96553_3747_1_2982 g T a)

theorem ec96553_3747_1_3007 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_246 g) ec96553_3747_1_1808 → @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1172 ec96553_3747_1_1808) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2578 g T a (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) ec96553_3747_1_1172 ec96553_3747_1_1808 (ec96553_3747_1_2981 g T a)

theorem ec96553_3747_1_3014 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_553 (ec96553_3747_1_2385 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_553 (ec96553_3747_1_154 T) (ec96553_3747_1_2385 g T a) (ec96553_3747_1_2983 g T a)

theorem ec96553_3747_1_3015 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_154 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_553) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_553 (ec96553_3747_1_154 T) (ec96553_3747_1_2385 g T a) (ec96553_3747_1_2983 g T a)

theorem ec96553_3747_1_3016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_553) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_553 (ec96553_3747_1_154 T) (ec96553_3747_1_2385 g T a) (ec96553_3747_1_2983 g T a)

theorem ec96553_3747_1_3025 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_160 ec96553_3747_1_1406 → @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1473 ec96553_3747_1_1406) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2683 g T a ec96553_3747_1_85 ec96553_3747_1_160 ec96553_3747_1_1473 ec96553_3747_1_1406 (ec96553_3747_1_2992 g T a)

theorem ec96553_3747_1_3028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_593 g) ec96553_3747_1_1138 → @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1181 ec96553_3747_1_1138) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a (ec96553_3747_1_576 g) (ec96553_3747_1_593 g) ec96553_3747_1_1181 ec96553_3747_1_1138 (ec96553_3747_1_3001 g T a)

theorem ec96553_3747_1_3049 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_593 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_527) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_527 (ec96553_3747_1_593 g) (ec96553_3747_1_2352 g T a) (ec96553_3747_1_3014 g T a)

theorem ec96553_3747_1_3050 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_527 (ec96553_3747_1_2352 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_527 (ec96553_3747_1_593 g) (ec96553_3747_1_2352 g T a) (ec96553_3747_1_3014 g T a)

theorem ec96553_3747_1_3051 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_593 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_527) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_527 (ec96553_3747_1_593 g) (ec96553_3747_1_2352 g T a) (ec96553_3747_1_3014 g T a)

theorem ec96553_3747_1_3052 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_89 ec96553_3747_1_1448 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_222 g T) ec96553_3747_1_89) (Nat.add ec96553_3747_1_1596 ec96553_3747_1_1448) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2784 g T a (ec96553_3747_1_222 g T) ec96553_3747_1_89 ec96553_3747_1_1596 ec96553_3747_1_1448 (ec96553_3747_1_3004 g T a)

theorem ec96553_3747_1_3053 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_1114 g T) ec96553_3747_1_1249 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_222 g T) (ec96553_3747_1_1114 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1597 ec96553_3747_1_1249) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2777 g T a (ec96553_3747_1_222 g T) (ec96553_3747_1_1114 g T) ec96553_3747_1_1597 ec96553_3747_1_1249 (ec96553_3747_1_3003 g T a)

theorem ec96553_3747_1_3067 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_713 g) ec96553_3747_1_985 → @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1123 ec96553_3747_1_985) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a (ec96553_3747_1_593 g) (ec96553_3747_1_713 g) ec96553_3747_1_1123 ec96553_3747_1_985 (ec96553_3747_1_3051 g T a)

theorem ec96553_3747_1_3068 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) ec96553_3747_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_507) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_507 ec96553_3747_1_84 (ec96553_3747_1_2339 g T a) (ec96553_3747_1_3050 g T a)

theorem ec96553_3747_1_3069 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_507) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_507 ec96553_3747_1_84 (ec96553_3747_1_2339 g T a) (ec96553_3747_1_3050 g T a)

theorem ec96553_3747_1_3070 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_507 (ec96553_3747_1_2339 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_507 ec96553_3747_1_84 (ec96553_3747_1_2339 g T a) (ec96553_3747_1_3050 g T a)

theorem ec96553_3747_1_3079 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g))) ec96553_3747_1_1454 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_3747_1_2672 g T a) (ec96553_3747_1_559 g) ec96553_3747_1_1454 (ec96553_3747_1_3041 g T a)

theorem ec96553_3747_1_3082 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_246 g) ec96553_3747_1_1943 → @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1455 ec96553_3747_1_1943) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2683 g T a (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) ec96553_3747_1_1455 ec96553_3747_1_1943 (ec96553_3747_1_3042 g T a)

theorem ec96553_3747_1_3084 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1295 ec96553_3747_1_1273) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2859 g T a (ec96553_3747_1_2870 g T a)

theorem ec96553_3747_1_3103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84) (Nat.mul (nat_lit 256) ec96553_3747_1_1103) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2571 g T a ec96553_3747_1_84 ec96553_3747_1_1103 (nat_lit 256) (ec96553_3747_1_3068 g T a)

theorem ec96553_3747_1_3104 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84)) (Nat.mul (nat_lit 10) ec96553_3747_1_1094) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2577 g T a ec96553_3747_1_84 ec96553_3747_1_1094 (nat_lit 10) (ec96553_3747_1_3069 g T a)

theorem ec96553_3747_1_3109 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_492) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_492 ec96553_3747_1_93 (ec96553_3747_1_2311 g T a) (ec96553_3747_1_3070 g T a)

theorem ec96553_3747_1_3110 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_492 (ec96553_3747_1_2311 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_492 ec96553_3747_1_93 (ec96553_3747_1_2311 g T a) (ec96553_3747_1_3070 g T a)

theorem ec96553_3747_1_3111 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_492) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_492 ec96553_3747_1_93 (ec96553_3747_1_2311 g T a) (ec96553_3747_1_3070 g T a)

theorem ec96553_3747_1_3114 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1295 ec96553_3747_1_1273) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3084 g T a (ec96553_3747_1_2657 g)

theorem ec96553_3747_1_3116 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_593 g) ec96553_3747_1_1444 → @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1454 ec96553_3747_1_1444) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a (ec96553_3747_1_576 g) (ec96553_3747_1_593 g) ec96553_3747_1_1454 ec96553_3747_1_1444 (ec96553_3747_1_3079 g T a)

theorem ec96553_3747_1_3123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_93 ec96553_3747_1_1070 → @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1142 ec96553_3747_1_1070) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_1142 ec96553_3747_1_1070 (ec96553_3747_1_3104 g T a)

theorem ec96553_3747_1_3130 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1526 ec96553_3747_1_1485) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2851 g T a (ec96553_3747_1_2933 g T a)

theorem ec96553_3747_1_3137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_713 g) ec96553_3747_1_1422 → @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1432 ec96553_3747_1_1422) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a (ec96553_3747_1_593 g) (ec96553_3747_1_713 g) ec96553_3747_1_1432 ec96553_3747_1_1422 (ec96553_3747_1_3094 g T a)

theorem ec96553_3747_1_3139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_472 (ec96553_3747_1_2291 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_472 ec96553_3747_1_98 (ec96553_3747_1_2291 g T a) (ec96553_3747_1_3110 g T a)

theorem ec96553_3747_1_3140 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_472) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_472 ec96553_3747_1_98 (ec96553_3747_1_2291 g T a) (ec96553_3747_1_3110 g T a)

theorem ec96553_3747_1_3141 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) ec96553_3747_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_472) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_472 ec96553_3747_1_98 (ec96553_3747_1_2291 g T a) (ec96553_3747_1_3110 g T a)

theorem ec96553_3747_1_3147 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1526 ec96553_3747_1_1485) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3130 g T a (ec96553_3747_1_2331 g T)

theorem ec96553_3747_1_3150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1859) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1859 Bool.false (nat_lit 131071) (ec96553_3747_1_3114 g T a)

theorem ec96553_3747_1_3152 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1257 ec96553_3747_1_1289) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2964 g T a (ec96553_3747_1_2569 g T a ec96553_3747_1_659 (ec96553_3747_1_462 g) (ec96553_3747_1_2463 g T a) (ec96553_3747_1_2831 g T a))

theorem ec96553_3747_1_3154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1257 ec96553_3747_1_1289) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3152 g T a (ec96553_3747_1_368 g)

theorem ec96553_3747_1_3172 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_638 ec96553_3747_1_960 → @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1045 ec96553_3747_1_960) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a ec96553_3747_1_98 ec96553_3747_1_638 ec96553_3747_1_1045 ec96553_3747_1_960 (ec96553_3747_1_3140 g T a)

theorem ec96553_3747_1_3180 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_440 (ec96553_3747_1_2250 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_440 (ec96553_3747_1_713 g) (ec96553_3747_1_2250 g T a) (ec96553_3747_1_3139 g T a)

theorem ec96553_3747_1_3181 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_440) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_440 (ec96553_3747_1_713 g) (ec96553_3747_1_2250 g T a) (ec96553_3747_1_3139 g T a)

theorem ec96553_3747_1_3182 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_713 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_440) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_440 (ec96553_3747_1_713 g) (ec96553_3747_1_2250 g T a) (ec96553_3747_1_3139 g T a)

theorem ec96553_3747_1_3190 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1856) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1856 Bool.false (nat_lit 131071) (ec96553_3747_1_3154 g T a)

theorem ec96553_3747_1_3205 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_405) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_405 ec96553_3747_1_638 (ec96553_3747_1_2169 g T a) (ec96553_3747_1_3180 g T a)

theorem ec96553_3747_1_3206 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_405 (ec96553_3747_1_2169 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_405 ec96553_3747_1_638 (ec96553_3747_1_2169 g T a) (ec96553_3747_1_3180 g T a)

theorem ec96553_3747_1_3207 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_405) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_405 ec96553_3747_1_638 (ec96553_3747_1_2169 g T a) (ec96553_3747_1_3180 g T a)

theorem ec96553_3747_1_3208 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_1987 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1874 ec96553_3747_1_1987) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1874 ec96553_3747_1_1987 Bool.false Bool.false (ec96553_3747_1_3190 g T a)

theorem ec96553_3747_1_3234 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_83 g) ec96553_3747_1_1241 → @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_970 ec96553_3747_1_1241) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2574 g T a ec96553_3747_1_638 (ec96553_3747_1_83 g) ec96553_3747_1_970 ec96553_3747_1_1241 (ec96553_3747_1_3207 g T a)

theorem ec96553_3747_1_3238 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_392 (ec96553_3747_1_1969 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_392 (ec96553_3747_1_781 g T) (ec96553_3747_1_1969 g T a) (ec96553_3747_1_3206 g T a)

theorem ec96553_3747_1_3239 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_781 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_392) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_392 (ec96553_3747_1_781 g T) (ec96553_3747_1_1969 g T a) (ec96553_3747_1_3206 g T a)

theorem ec96553_3747_1_3240 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_781 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_392) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_392 (ec96553_3747_1_781 g T) (ec96553_3747_1_1969 g T a) (ec96553_3747_1_3206 g T a)

theorem ec96553_3747_1_3241 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1241 ec96553_3747_1_1216) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2941 g T a (ec96553_3747_1_2953 g T a)

theorem ec96553_3747_1_3254 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) ec96553_3747_1_904 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164)) (Nat.add ec96553_3747_1_1390 ec96553_3747_1_904) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2710 g T a (ec96553_3747_1_800 g T a) ec96553_3747_1_164 ec96553_3747_1_1390 ec96553_3747_1_904 (ec96553_3747_1_3211 g T a)

theorem ec96553_3747_1_3261 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_800 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_355) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_355 (ec96553_3747_1_800 g T a) (ec96553_3747_1_1635 g T a) (ec96553_3747_1_3238 g T a)

theorem ec96553_3747_1_3262 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_355 (ec96553_3747_1_1635 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_355 (ec96553_3747_1_800 g T a) (ec96553_3747_1_1635 g T a) (ec96553_3747_1_3238 g T a)

theorem ec96553_3747_1_3263 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_800 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_355) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_355 (ec96553_3747_1_800 g T a) (ec96553_3747_1_1635 g T a) (ec96553_3747_1_3238 g T a)

theorem ec96553_3747_1_3267 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_799 g T a) ec96553_3747_1_1582 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_799 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_926 ec96553_3747_1_1582) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2574 g T a (ec96553_3747_1_781 g T) (ec96553_3747_1_799 g T a) ec96553_3747_1_926 ec96553_3747_1_1582 (ec96553_3747_1_3240 g T a)

theorem ec96553_3747_1_3284 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1263 ec96553_3747_1_1157) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2894 g T a (ec96553_3747_1_3016 g T a)

theorem ec96553_3747_1_3287 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_358 g) ec96553_3747_1_1321 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_404 g a) (ec96553_3747_1_358 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1567 ec96553_3747_1_1321) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2777 g T a (ec96553_3747_1_404 g a) (ec96553_3747_1_358 g) ec96553_3747_1_1567 ec96553_3747_1_1321 (ec96553_3747_1_3236 g T a)

theorem ec96553_3747_1_3291 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_800 g T a))) (Nat.mul (nat_lit 2) ec96553_3747_1_903) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2577 g T a (ec96553_3747_1_800 g T a) ec96553_3747_1_903 (nat_lit 2) (ec96553_3747_1_3263 g T a)

theorem ec96553_3747_1_3292 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_319) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_319 ec96553_3747_1_468 (ec96553_3747_1_1431 g T a) (ec96553_3747_1_3262 g T a)

theorem ec96553_3747_1_3293 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_319 (ec96553_3747_1_1431 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_319 ec96553_3747_1_468 (ec96553_3747_1_1431 g T a) (ec96553_3747_1_3262 g T a)

theorem ec96553_3747_1_3294 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) ec96553_3747_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_319) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_319 ec96553_3747_1_468 (ec96553_3747_1_1431 g T a) (ec96553_3747_1_3262 g T a)

theorem ec96553_3747_1_3298 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_164 ec96553_3747_1_770 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_896 ec96553_3747_1_770) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2576 g T a (ec96553_3747_1_800 g T a) ec96553_3747_1_164 ec96553_3747_1_896 ec96553_3747_1_770 (ec96553_3747_1_3261 g T a)

theorem ec96553_3747_1_3310 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_395 g T) ec96553_3747_1_750 → @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1790 ec96553_3747_1_750) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a (ec96553_3747_1_294 g T) (ec96553_3747_1_395 g T) ec96553_3747_1_1790 ec96553_3747_1_750 (ec96553_3747_1_3284 g T a)

theorem ec96553_3747_1_3313 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89)) (Nat.mul (nat_lit 10) ec96553_3747_1_1373) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2687 g T a ec96553_3747_1_89 ec96553_3747_1_1373 (nat_lit 10) (ec96553_3747_1_3272 g T a)

theorem ec96553_3747_1_3315 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89) (Nat.mul (nat_lit 2) ec96553_3747_1_1382) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2702 g T a ec96553_3747_1_89 ec96553_3747_1_1382 (nat_lit 2) (ec96553_3747_1_3273 g T a)

theorem ec96553_3747_1_3332 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec96553_3747_1_468) (Nat.mul (nat_lit 3) ec96553_3747_1_859) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2571 g T a ec96553_3747_1_468 ec96553_3747_1_859 (nat_lit 3) (ec96553_3747_1_3294 g T a)

theorem ec96553_3747_1_3333 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468)) (Nat.mul (nat_lit 594) ec96553_3747_1_873) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2577 g T a ec96553_3747_1_468 ec96553_3747_1_873 (nat_lit 594) (ec96553_3747_1_3292 g T a)

theorem ec96553_3747_1_3335 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_252 (ec96553_3747_1_879 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_252 (ec96553_3747_1_558 g T a) (ec96553_3747_1_879 g T) (ec96553_3747_1_3293 g T a)

theorem ec96553_3747_1_3336 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_558 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_252 (ec96553_3747_1_558 g T a) (ec96553_3747_1_879 g T) (ec96553_3747_1_3293 g T a)

theorem ec96553_3747_1_3337 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_558 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_252 (ec96553_3747_1_558 g T a) (ec96553_3747_1_879 g T) (ec96553_3747_1_3293 g T a)

theorem ec96553_3747_1_3339 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_89 ec96553_3747_1_790 → @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_873 ec96553_3747_1_790) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_873 ec96553_3747_1_790 (ec96553_3747_1_3292 g T a)

theorem ec96553_3747_1_3353 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1357 ec96553_3747_1_928) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2578 g T a (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) ec96553_3747_1_1357 ec96553_3747_1_928 (ec96553_3747_1_2565 g T a ec96553_3747_1_708 (ec96553_3747_1_979 g T) (ec96553_3747_1_2524 g T a) (ec96553_3747_1_2567 g T a)) (ec96553_3747_1_3239 g T a)

theorem ec96553_3747_1_3360 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) ec96553_3747_1_226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_175) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_175 ec96553_3747_1_226 (ec96553_3747_1_673 g T) (ec96553_3747_1_3335 g T a)

theorem ec96553_3747_1_3361 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_226) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_175) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_175 ec96553_3747_1_226 (ec96553_3747_1_673 g T) (ec96553_3747_1_3335 g T a)

theorem ec96553_3747_1_3362 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_175 (ec96553_3747_1_673 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_175 ec96553_3747_1_226 (ec96553_3747_1_673 g T) (ec96553_3747_1_3335 g T a)

theorem ec96553_3747_1_3363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_558 g T a))) (Nat.mul (nat_lit 65536) ec96553_3747_1_840) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2577 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_840 (nat_lit 65536) (ec96553_3747_1_3336 g T a)

theorem ec96553_3747_1_3367 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_148 ec96553_3747_1_1137 → @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_892 ec96553_3747_1_1137) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2574 g T a ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_892 ec96553_3747_1_1137 (ec96553_3747_1_3333 g T a)

theorem ec96553_3747_1_3370 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_489 ec96553_3747_1_905 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_489) (Nat.add ec96553_3747_1_850 ec96553_3747_1_905) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2576 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_489 ec96553_3747_1_850 ec96553_3747_1_905 (ec96553_3747_1_3337 g T a)

theorem ec96553_3747_1_3372 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) ec96553_3747_1_1162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1409 ec96553_3747_1_1162) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2710 g T a ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_1409 ec96553_3747_1_1162 (ec96553_3747_1_3313 g T a)

theorem ec96553_3747_1_3375 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1357 ec96553_3747_1_928) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3353 g T a (ec96553_3747_1_2393 g T)

theorem ec96553_3747_1_3379 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_997 g T a))) (Nat.mul (nat_lit 2) ec96553_3747_1_1360) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2687 g T a (ec96553_3747_1_997 g T a) ec96553_3747_1_1360 (nat_lit 2) (ec96553_3747_1_3346 g T a)

theorem ec96553_3747_1_3381 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_404 g a) ec96553_3747_1_1566 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_606 g T) (ec96553_3747_1_404 g a)) (Nat.add ec96553_3747_1_1556 ec96553_3747_1_1566) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2784 g T a (ec96553_3747_1_606 g T) (ec96553_3747_1_404 g a) ec96553_3747_1_1556 ec96553_3747_1_1566 (ec96553_3747_1_3323 g T a)

theorem ec96553_3747_1_3384 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_1047 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1353 ec96553_3747_1_1047) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2685 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_1353 ec96553_3747_1_1047 (ec96553_3747_1_3341 g T a)

theorem ec96553_3747_1_3385 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_254 g T ec96553_3747_1_89) ec96553_3747_1_2074 → @Eq.{1} Real (ec96553_3747_1_606 g T) (ec96553_3747_1_254 g T ec96553_3747_1_89) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1559 ec96553_3747_1_2074) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2786 g T a (ec96553_3747_1_606 g T) (ec96553_3747_1_254 g T ec96553_3747_1_89) ec96553_3747_1_1559 ec96553_3747_1_2074 (ec96553_3747_1_3324 g T a)

theorem ec96553_3747_1_3390 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) ec96553_3747_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_129) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_129 ec96553_3747_1_89 (ec96553_3747_1_581 g T) (ec96553_3747_1_3362 g T a)

theorem ec96553_3747_1_3391 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_129) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_129 ec96553_3747_1_89 (ec96553_3747_1_581 g T) (ec96553_3747_1_3362 g T a)

theorem ec96553_3747_1_3392 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_129 (ec96553_3747_1_581 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_129 ec96553_3747_1_89 (ec96553_3747_1_581 g T) (ec96553_3747_1_3362 g T a)

theorem ec96553_3747_1_3393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_154 T) ec96553_3747_1_1161 → @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_808 ec96553_3747_1_1161) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2574 g T a ec96553_3747_1_226 (ec96553_3747_1_154 T) ec96553_3747_1_808 ec96553_3747_1_1161 (ec96553_3747_1_3361 g T a)

theorem ec96553_3747_1_3405 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_1676 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_869 ec96553_3747_1_1676) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2573 g T a (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_869 ec96553_3747_1_1676 (ec96553_3747_1_3363 g T a)

theorem ec96553_3747_1_3410 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1751) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1751 Bool.false (nat_lit 131071) (ec96553_3747_1_3375 g T a)

theorem ec96553_3747_1_3421 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_226 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_815) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_226 (nat_lit 0) ec96553_3747_1_815 (ec96553_3747_1_2572 g T a) (ec96553_3747_1_3360 g T a)

theorem ec96553_3747_1_3422 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_815) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3421 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

theorem ec96553_3747_1_3423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) ec96553_3747_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 ec96553_3747_1_72) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a ec96553_3747_1_72 ec96553_3747_1_164 (ec96553_3747_1_453 g T) (ec96553_3747_1_3392 g T a)

theorem ec96553_3747_1_3424 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 ec96553_3747_1_72) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a ec96553_3747_1_72 ec96553_3747_1_164 (ec96553_3747_1_453 g T) (ec96553_3747_1_3392 g T a)

theorem ec96553_3747_1_3425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a) ec96553_3747_1_72 (ec96553_3747_1_453 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2568 g T a ec96553_3747_1_72 ec96553_3747_1_164 (ec96553_3747_1_453 g T) (ec96553_3747_1_3392 g T a)

theorem ec96553_3747_1_3428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89) (Nat.mul (nat_lit 2) ec96553_3747_1_790) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2571 g T a ec96553_3747_1_89 ec96553_3747_1_790 (nat_lit 2) (ec96553_3747_1_3390 g T a)

theorem ec96553_3747_1_3429 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89)) (Nat.mul (nat_lit 10) ec96553_3747_1_787) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2577 g T a ec96553_3747_1_89 ec96553_3747_1_787 (nat_lit 10) (ec96553_3747_1_3391 g T a)

theorem ec96553_3747_1_3434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_91 g) ec96553_3747_1_1313 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1340 ec96553_3747_1_1313) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2705 g T a (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) ec96553_3747_1_1340 ec96553_3747_1_1313 (ec96553_3747_1_3396 g T a)

theorem ec96553_3747_1_3440 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (ec96553_3747_1_395 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_727 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2569 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4695638036)) (ec96553_3747_1_3425 g T a)

theorem ec96553_3747_1_3441 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_395 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_727 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2565 g T a (nat_lit 1) (ec96553_3747_1_395 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4695638036)) (ec96553_3747_1_3425 g T a)

theorem ec96553_3747_1_3445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec96553_3747_1_164) (Nat.mul (nat_lit 1048576) ec96553_3747_1_770) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2571 g T a ec96553_3747_1_164 ec96553_3747_1_770 (nat_lit 1048576) (ec96553_3747_1_3423 g T a)

theorem ec96553_3747_1_3446 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_838) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_838 Bool.false (nat_lit 131071) (ec96553_3747_1_3422 g T a)

theorem ec96553_3747_1_3448 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_468 ec96553_3747_1_859 → @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_768 ec96553_3747_1_859) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a ec96553_3747_1_164 ec96553_3747_1_468 ec96553_3747_1_768 ec96553_3747_1_859 (ec96553_3747_1_3424 g T a)

theorem ec96553_3747_1_3449 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) ec96553_3747_1_1057 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_824 ec96553_3747_1_1057) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2575 g T a ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_824 ec96553_3747_1_1057 (ec96553_3747_1_3429 g T a)

theorem ec96553_3747_1_3462 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_484 ec96553_3747_1_1064 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_830 g T a) ec96553_3747_1_484) (Nat.add ec96553_3747_1_1543 ec96553_3747_1_1064) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2784 g T a (ec96553_3747_1_830 g T a) ec96553_3747_1_484 ec96553_3747_1_1543 ec96553_3747_1_1064 (ec96553_3747_1_3418 g T a)

theorem ec96553_3747_1_3467 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_606 g T) (ec96553_3747_1_404 g a)) ec96553_3747_1_2083 → @Eq.{1} Real (ec96553_3747_1_830 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_606 g T) (ec96553_3747_1_404 g a)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1535 ec96553_3747_1_2083) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2786 g T a (ec96553_3747_1_830 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_606 g T) (ec96553_3747_1_404 g a)) ec96553_3747_1_1535 ec96553_3747_1_2083 (ec96553_3747_1_3417 g T a)

theorem ec96553_3747_1_3468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_770) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2573 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_770 (ec96553_3747_1_2572 g T a) (ec96553_3747_1_3423 g T a)

theorem ec96553_3747_1_3469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_770) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3468 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_3747_1_3471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) ec96553_3747_1_1005 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_752 ec96553_3747_1_1005) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2575 g T a (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g) ec96553_3747_1_752 ec96553_3747_1_1005 (ec96553_3747_1_3441 g T a)

theorem ec96553_3747_1_3478 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1181 ec96553_3747_1_1138) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3028 g T a (ec96553_3747_1_3049 g T a)

theorem ec96553_3747_1_3480 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1181 ec96553_3747_1_1138) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3478 g T a (ec96553_3747_1_563 g)

theorem ec96553_3747_1_3487 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_154 T)) ec96553_3747_1_1258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1324 ec96553_3747_1_1258) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2710 g T a (ec96553_3747_1_91 g) (ec96553_3747_1_154 T) ec96553_3747_1_1324 ec96553_3747_1_1258 (ec96553_3747_1_3457 g T a)

theorem ec96553_3747_1_3489 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 428095486)) ec96553_3747_1_792) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_792 Bool.true (nat_lit 428095486) (ec96553_3747_1_3469 g T a)

theorem ec96553_3747_1_3509 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1327 ec96553_3747_1_896) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2846 g T a (ec96553_3747_1_3261 g T a)

theorem ec96553_3747_1_3511 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1746) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1746 Bool.false (nat_lit 131071) (ec96553_3747_1_3480 g T a)

theorem ec96553_3747_1_3517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_887 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_826 ec96553_3747_1_887) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_826 ec96553_3747_1_887 Bool.true Bool.false (ec96553_3747_1_3489 g T a)

theorem ec96553_3747_1_3525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1327 ec96553_3747_1_896) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3509 g T a (ec96553_3747_1_2598 g T a)

theorem ec96553_3747_1_3527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 100) ec96553_3747_1_1296) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2687 g T a (ec96553_3747_1_83 g) ec96553_3747_1_1296 (nat_lit 100) (ec96553_3747_1_3496 g T a)

theorem ec96553_3747_1_3530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_85 ec96553_3747_1_1481 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1282 ec96553_3747_1_1481) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2685 g T a (ec96553_3747_1_83 g) ec96553_3747_1_85 ec96553_3747_1_1282 ec96553_3747_1_1481 (ec96553_3747_1_3499 g T a)

theorem ec96553_3747_1_3532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4695638036) ec96553_3747_1_727 (Nat.add (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec96553_3747_1_903) (ec96553_3747_1_744 ec96553_3747_1_697))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_800 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2856 g T a (ec96553_3747_1_3291 g T a)

theorem ec96553_3747_1_3533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4695638036) ec96553_3747_1_727 (Nat.add (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 2) ec96553_3747_1_903) (ec96553_3747_1_744 ec96553_3747_1_697))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_800 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3532 g T a (nat_lit 0)

theorem ec96553_3747_1_3534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_800 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3533 g T a (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_3535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)) (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) Bool.true → @LE.le.{0} Real Real.instLE (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_800 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3534 g T a Bool.true

theorem ec96553_3747_1_3536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_970 ec96553_3747_1_1241) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3234 g T a (ec96553_3747_1_2908 g T a)

theorem ec96553_3747_1_3564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1513 ec96553_3747_1_1393) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2954 g T a (ec96553_3747_1_3215 g T a)

theorem ec96553_3747_1_3566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_1774 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1724 ec96553_3747_1_1774) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1724 ec96553_3747_1_1774 Bool.false Bool.false (ec96553_3747_1_3525 g T a)

theorem ec96553_3747_1_3575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_970 ec96553_3747_1_1241) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3536 g T a (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_3578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_462 g) ec96553_3747_1_1344 → @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1301 ec96553_3747_1_1344) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a (ec96553_3747_1_163 g) (ec96553_3747_1_462 g) ec96553_3747_1_1301 ec96553_3747_1_1344 (ec96553_3747_1_3527 g T a)

theorem ec96553_3747_1_3591 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1513 ec96553_3747_1_1393) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3564 g T a (ec96553_3747_1_2598 g T a)

theorem ec96553_3747_1_3605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 12976127)) ec96553_3747_1_1703) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1703 Bool.false (nat_lit 12976127) (ec96553_3747_1_3575 g T a)

theorem ec96553_3747_1_3624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 3)) ec96553_3747_1_2007) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_2007 Bool.false (nat_lit 3) (ec96553_3747_1_3591 g T a)

theorem ec96553_3747_1_3631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_1647 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1723 ec96553_3747_1_1647) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1723 ec96553_3747_1_1647 Bool.false Bool.false (ec96553_3747_1_3605 g T a)

theorem ec96553_3747_1_3632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1319 ec96553_3747_1_782) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2576 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_217 ec96553_3747_1_1319 ec96553_3747_1_782 (ec96553_3747_1_2569 g T a ec96553_3747_1_671 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2481 g T a) (ec96553_3747_1_2821 g T a)) (ec96553_3747_1_3445 g T a)

theorem ec96553_3747_1_3635 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1454 ec96553_3747_1_1444) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3116 g T a (ec96553_3747_1_3093 g T a)

theorem ec96553_3747_1_3637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1454 ec96553_3747_1_1444) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3635 g T a (ec96553_3747_1_563 g)

theorem ec96553_3747_1_3640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1787 → @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1242 ec96553_3747_1_1787) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2683 g T a (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1242 ec96553_3747_1_1787 (ec96553_3747_1_3592 g T a)

theorem ec96553_3747_1_3662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1142 ec96553_3747_1_1070) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3123 g T a (ec96553_3747_1_3111 g T a)

theorem ec96553_3747_1_3663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1142 ec96553_3747_1_1070) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3662 g T a ec96553_3747_1_221

theorem ec96553_3747_1_3665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1172 ec96553_3747_1_1808) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3007 g T a (ec96553_3747_1_3241 g T a)

theorem ec96553_3747_1_3666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1123 ec96553_3747_1_985) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3067 g T a (ec96553_3747_1_3182 g T a)

theorem ec96553_3747_1_3667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1123 ec96553_3747_1_985) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3666 g T a (ec96553_3747_1_1957 g)

theorem ec96553_3747_1_3671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2047 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2026 ec96553_3747_1_2047) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2026 ec96553_3747_1_2047 Bool.false Bool.false (ec96553_3747_1_3624 g T a)

theorem ec96553_3747_1_3676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1986) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1986 Bool.false (nat_lit 524287) (ec96553_3747_1_3637 g T a)

theorem ec96553_3747_1_3679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_1331 g T)) (Nat.mul (nat_lit 2) ec96553_3747_1_1214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2702 g T a (ec96553_3747_1_1331 g T) ec96553_3747_1_1214 (nat_lit 2) (ec96553_3747_1_3647 g T a)

theorem ec96553_3747_1_3684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 12976127)) ec96553_3747_1_1689) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1689 Bool.false (nat_lit 12976127) (ec96553_3747_1_3663 g T a)

theorem ec96553_3747_1_3696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1244 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1212 ec96553_3747_1_1244) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2703 g T a (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) ec96553_3747_1_1212 ec96553_3747_1_1244 (ec96553_3747_1_3644 g T a)

theorem ec96553_3747_1_3700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1172 ec96553_3747_1_1808) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3665 g T a (ec96553_3747_1_2664 g)

theorem ec96553_3747_1_3701 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1678) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1678 Bool.false (nat_lit 131071) (ec96553_3747_1_3667 g T a)

theorem ec96553_3747_1_3724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1432 ec96553_3747_1_1422) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3137 g T a (ec96553_3747_1_3167 g T a)

theorem ec96553_3747_1_3728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1432 ec96553_3747_1_1422) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3724 g T a (ec96553_3747_1_1957 g)

theorem ec96553_3747_1_3731 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84)) (Nat.mul (nat_lit 10) ec96553_3747_1_1165) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2687 g T a ec96553_3747_1_84 ec96553_3747_1_1165 (nat_lit 10) (ec96553_3747_1_3687 g T a)

theorem ec96553_3747_1_3733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84) (Nat.mul (nat_lit 256) ec96553_3747_1_1174) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2702 g T a ec96553_3747_1_84 ec96553_3747_1_1174 (nat_lit 256) (ec96553_3747_1_3688 g T a)

theorem ec96553_3747_1_3735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_2108) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_2108 Bool.false (nat_lit 131071) (ec96553_3747_1_3700 g T a)

theorem ec96553_3747_1_3736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_1758 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1685 ec96553_3747_1_1758) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1685 ec96553_3747_1_1758 Bool.false Bool.false (ec96553_3747_1_3701 g T a)

theorem ec96553_3747_1_3754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1473 ec96553_3747_1_1406) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3025 g T a (ec96553_3747_1_3315 g T a)

theorem ec96553_3747_1_3760 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1473 ec96553_3747_1_1406) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3754 g T a ec96553_3747_1_210

theorem ec96553_3747_1_3762 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_91 g)) ec96553_3747_1_1367 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g))) (Nat.add ec96553_3747_1_1470 ec96553_3747_1_1367) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2782 g T a (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g) ec96553_3747_1_1470 ec96553_3747_1_1367 (ec96553_3747_1_3708 g T a)

theorem ec96553_3747_1_3768 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_997 g T a))) (Nat.mul (nat_lit 2) ec96553_3747_1_1360) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18780455104) ec96553_3747_1_839 (Nat.add (Nat.add ec96553_3747_1_2793 ec96553_3747_1_2797) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec96553_3747_1_1360) ec96553_3747_1_1244)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (Nat.add ec96553_3747_1_2793 ec96553_3747_1_2797) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_997 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a) (Nat.add ec96553_3747_1_2793 ec96553_3747_1_2797) (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_997 g T a)) ec96553_3747_1_1244 (Nat.mul (nat_lit 2) ec96553_3747_1_1360) (ec96553_3747_1_3597 g T a)

theorem ec96553_3747_1_3773 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2276 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2114 ec96553_3747_1_2276) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_2114 ec96553_3747_1_2276 Bool.false Bool.true (ec96553_3747_1_3735 g T a)

theorem ec96553_3747_1_3776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_93 ec96553_3747_1_1156 → @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1203 ec96553_3747_1_1156) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_1203 ec96553_3747_1_1156 (ec96553_3747_1_3731 g T a)

theorem ec96553_3747_1_3780 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1965) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1965 Bool.false (nat_lit 524287) (ec96553_3747_1_3728 g T a)

theorem ec96553_3747_1_3796 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1199 ec96553_3747_1_822) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2971 g T a (ec96553_3747_1_3428 g T a)

theorem ec96553_3747_1_3797 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1199 ec96553_3747_1_822) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3796 g T a ec96553_3747_1_210

theorem ec96553_3747_1_3801 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1974) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1974 Bool.false (nat_lit 524287) (ec96553_3747_1_3760 g T a)

theorem ec96553_3747_1_3804 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1045 ec96553_3747_1_960) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3172 g T a (ec96553_3747_1_3205 g T a)

theorem ec96553_3747_1_3805 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_808 ec96553_3747_1_1161) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3393 g T a (ec96553_3747_1_3015 g T a)

theorem ec96553_3747_1_3807 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1045 ec96553_3747_1_960) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3804 g T a ec96553_3747_1_1050

theorem ec96553_3747_1_3810 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1655) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1655 Bool.false (nat_lit 131071) (ec96553_3747_1_3797 g T a)

theorem ec96553_3747_1_3812 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_808 ec96553_3747_1_1161) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_3805 g T a (ec96553_3747_1_2139 T hT)

theorem ec96553_3747_1_3817 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2002 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1978 ec96553_3747_1_2002) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_1978 ec96553_3747_1_2002 Bool.false Bool.false (ec96553_3747_1_3780 g T a)

theorem ec96553_3747_1_3826 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_638 ec96553_3747_1_1105 → @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1124 ec96553_3747_1_1105) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a ec96553_3747_1_98 ec96553_3747_1_638 ec96553_3747_1_1124 ec96553_3747_1_1105 (ec96553_3747_1_3793 g T a)

theorem ec96553_3747_1_3844 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 12976127)) ec96553_3747_1_1641) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1641 Bool.false (nat_lit 12976127) (ec96553_3747_1_3807 g T a)

theorem ec96553_3747_1_3846 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1631) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1631 Bool.false (nat_lit 131071) (ec96553_3747_1_3812 g T hT a)

theorem ec96553_3747_1_3850 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_1939 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1994 ec96553_3747_1_1939) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_1994 ec96553_3747_1_1939 Bool.false Bool.false (ec96553_3747_1_3801 g T a)

theorem ec96553_3747_1_3853 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2228 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1668 ec96553_3747_1_2228) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1668 ec96553_3747_1_2228 Bool.false Bool.false (ec96553_3747_1_3810 g T a)

theorem ec96553_3747_1_3868 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_83 g) ec96553_3747_1_1282 → @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1109 ec96553_3747_1_1282) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2705 g T a ec96553_3747_1_638 (ec96553_3747_1_83 g) ec96553_3747_1_1109 ec96553_3747_1_1282 (ec96553_3747_1_3837 g T a)

theorem ec96553_3747_1_3874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1657 ec96553_3747_1_2266) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1657 ec96553_3747_1_2266 Bool.false Bool.false (ec96553_3747_1_3844 g T a)

theorem ec96553_3747_1_3882 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_892 ec96553_3747_1_1137) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3367 g T a (ec96553_3747_1_3103 g T a)

theorem ec96553_3747_1_3883 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_892 ec96553_3747_1_1137) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3882 g T a ec96553_3747_1_344

theorem ec96553_3747_1_3887 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_510 g) ec96553_3747_1_1495 → @Eq.{1} Real (ec96553_3747_1_642 g) (ec96553_3747_1_510 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1433 ec96553_3747_1_1495) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2786 g T a (ec96553_3747_1_642 g) (ec96553_3747_1_510 g) ec96553_3747_1_1433 ec96553_3747_1_1495 (ec96553_3747_1_3849 g T a)

theorem ec96553_3747_1_3904 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 506879)) ec96553_3747_1_1654) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1654 Bool.false (nat_lit 506879) (ec96553_3747_1_3883 g T a)

theorem ec96553_3747_1_3906 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_803 g T a) ec96553_3747_1_1643 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_803 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1067 ec96553_3747_1_1643) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2705 g T a (ec96553_3747_1_781 g T) (ec96553_3747_1_803 g T a) ec96553_3747_1_1067 ec96553_3747_1_1643 (ec96553_3747_1_3863 g T a)

theorem ec96553_3747_1_3917 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1282 ec96553_3747_1_1481) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3530 g T a (ec96553_3747_1_2990 g T a)

theorem ec96553_3747_1_3927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2191 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1666 ec96553_3747_1_2191) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1666 ec96553_3747_1_2191 Bool.false Bool.false (ec96553_3747_1_3904 g T a)

theorem ec96553_3747_1_3928 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec96553_3747_1_159 g T))) (Nat.mul (nat_lit 8) ec96553_3747_1_1035) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2687 g T a (ec96553_3747_1_159 g T) ec96553_3747_1_1035 (nat_lit 8) (ec96553_3747_1_3897 g T a)

theorem ec96553_3747_1_3948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_824 ec96553_3747_1_1057) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3449 g T a (ec96553_3747_1_3109 g T a)

theorem ec96553_3747_1_3971 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec96553_3747_1_468) (Nat.mul (nat_lit 4) ec96553_3747_1_1004) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2702 g T a ec96553_3747_1_468 ec96553_3747_1_1004 (nat_lit 4) (ec96553_3747_1_3931 g T a)

theorem ec96553_3747_1_3977 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_89 ec96553_3747_1_1382 → @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_999 ec96553_3747_1_1382) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_999 ec96553_3747_1_1382 (ec96553_3747_1_3937 g T a)

theorem ec96553_3747_1_3982 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_762 g T) ec96553_3747_1_1522 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1079 ec96553_3747_1_1522) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2703 g T a (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) ec96553_3747_1_1079 ec96553_3747_1_1522 (ec96553_3747_1_3928 g T a)

theorem ec96553_3747_1_3987 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) ec96553_3747_1_98 ec96553_3747_1_1042 → @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1604 ec96553_3747_1_1042) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_1604 ec96553_3747_1_1042 (ec96553_3747_1_3948 g T a)

theorem ec96553_3747_1_3998 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1545 ec96553_3747_1_1073) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2683 g T a (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) ec96553_3747_1_1545 ec96553_3747_1_1073 (ec96553_3747_1_2679 g T a ec96553_3747_1_807 (ec96553_3747_1_979 g T) (ec96553_3747_1_2645 g T a) (ec96553_3747_1_2670 g T a)) (ec96553_3747_1_3864 g T a)

theorem ec96553_3747_1_4011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_1220 g T a) ec96553_3747_1_1098 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1365 g T) (ec96553_3747_1_1220 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1399 ec96553_3747_1_1098) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2778 g T a (ec96553_3747_1_1365 g T) (ec96553_3747_1_1220 g T a) ec96553_3747_1_1399 ec96553_3747_1_1098 (ec96553_3747_1_3953 g T a)

theorem ec96553_3747_1_4012 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec96553_3747_1_558 g T a))) (Nat.mul (nat_lit 65536) ec96553_3747_1_971) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2687 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_971 (nat_lit 65536) (ec96553_3747_1_3965 g T a)

theorem ec96553_3747_1_4020 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_497 ec96553_3747_1_1020 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_497) (Nat.add ec96553_3747_1_964 ec96553_3747_1_1020) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2685 g T a (ec96553_3747_1_558 g T a) ec96553_3747_1_497 ec96553_3747_1_964 ec96553_3747_1_1020 (ec96553_3747_1_3964 g T a)

theorem ec96553_3747_1_4025 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1545 ec96553_3747_1_1073) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3998 g T a (ec96553_3747_1_2393 g T)

theorem ec96553_3747_1_4027 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_606 g T) (ec96553_3747_1_404 g a)) (Nat.add ec96553_3747_1_1556 ec96553_3747_1_1566) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3381 g T a (ec96553_3747_1_3235 g T a)

theorem ec96553_3747_1_4036 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1490 ec96553_3747_1_1232) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2975 g T a (ec96553_3747_1_3679 g T a)

theorem ec96553_3747_1_4042 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_752 ec96553_3747_1_1005) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3471 g T a (ec96553_3747_1_3181 g T a)

theorem ec96553_3747_1_4053 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_154 T) ec96553_3747_1_1270 → @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_933 ec96553_3747_1_1270) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2705 g T a ec96553_3747_1_226 (ec96553_3747_1_154 T) ec96553_3747_1_933 ec96553_3747_1_1270 (ec96553_3747_1_4007 g T a)

theorem ec96553_3747_1_4063 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_1853 → @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1000 ec96553_3747_1_1853) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2703 g T a (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) ec96553_3747_1_1000 ec96553_3747_1_1853 (ec96553_3747_1_4012 g T a)

theorem ec96553_3747_1_4069 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1912) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1912 Bool.false (nat_lit 524287) (ec96553_3747_1_4025 g T a)

theorem ec96553_3747_1_4071 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_106 g) ec96553_3747_1_1599 → @Eq.{1} Real (ec96553_3747_1_106 g) (ec96553_3747_1_464 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1386 ec96553_3747_1_1599) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a (ec96553_3747_1_464 g) (ec96553_3747_1_106 g) ec96553_3747_1_1386 ec96553_3747_1_1599 (ec96553_3747_1_4021 g T a)

theorem ec96553_3747_1_4077 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (ec96553_3747_1_979 g T) ec96553_3747_1_1362 → @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1564 ec96553_3747_1_1362) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2580 g T a (ec96553_3747_1_916 g T) (ec96553_3747_1_979 g T) ec96553_3747_1_1564 ec96553_3747_1_1362 (ec96553_3747_1_4042 g T a)

theorem ec96553_3747_1_4090 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_226 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_930) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_226 (nat_lit 0) ec96553_3747_1_930 (ec96553_3747_1_2692 g T a) (ec96553_3747_1_4006 g T a)

theorem ec96553_3747_1_4094 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_930) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4090 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

theorem ec96553_3747_1_4096 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec96553_3747_1_164) (Nat.mul (nat_lit 1048576) ec96553_3747_1_912) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2702 g T a ec96553_3747_1_164 ec96553_3747_1_912 (nat_lit 1048576) (ec96553_3747_1_4051 g T a)

theorem ec96553_3747_1_4099 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_468 ec96553_3747_1_1004 → @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_904 ec96553_3747_1_1004) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a ec96553_3747_1_164 ec96553_3747_1_468 ec96553_3747_1_904 ec96553_3747_1_1004 (ec96553_3747_1_4049 g T a)

theorem ec96553_3747_1_4102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_489) (Nat.add ec96553_3747_1_850 ec96553_3747_1_905) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3370 g T a (ec96553_3747_1_3332 g T a)

theorem ec96553_3747_1_4113 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1930 ec96553_3747_1_2300) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_1930 ec96553_3747_1_2300 Bool.false Bool.false (ec96553_3747_1_4069 g T a)

theorem ec96553_3747_1_4117 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1490 ec96553_3747_1_1232) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4036 g T a (ec96553_3747_1_2808 g T)

theorem ec96553_3747_1_4119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2566 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_896 ec96553_3747_1_770) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3298 g T a (ec96553_3747_1_3423 g T a)

theorem ec96553_3747_1_4120 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_873 ec96553_3747_1_790) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3339 g T a (ec96553_3747_1_3390 g T a)

theorem ec96553_3747_1_4121 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_873 ec96553_3747_1_790) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4120 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_3747_1_4123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_912) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2703 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_912 (ec96553_3747_1_2692 g T a) (ec96553_3747_1_4051 g T a)

theorem ec96553_3747_1_4125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_912) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4123 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_3747_1_4129 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_968) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_968 Bool.false (nat_lit 524287) (ec96553_3747_1_4094 g T a)

theorem ec96553_3747_1_4132 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_713 g)) ec96553_3747_1_1413 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_867 ec96553_3747_1_1413) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2710 g T a (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g) ec96553_3747_1_867 ec96553_3747_1_1413 (ec96553_3747_1_4086 g T a)

theorem ec96553_3747_1_4148 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_768 ec96553_3747_1_859) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3448 g T a (ec96553_3747_1_3294 g T a)

theorem ec96553_3747_1_4149 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_768 ec96553_3747_1_859) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4148 g T a ec96553_3747_1_586

theorem ec96553_3747_1_4150 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 129499135)) ec96553_3747_1_1544) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1544 Bool.false (nat_lit 129499135) (ec96553_3747_1_4121 g T a)

theorem ec96553_3747_1_4157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1790 ec96553_3747_1_750) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3310 g T a (ec96553_3747_1_3440 g T a)

theorem ec96553_3747_1_4159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1564 ec96553_3747_1_1362) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4077 g T a (ec96553_3747_1_2569 g T a ec96553_3747_1_708 (ec96553_3747_1_979 g T) (ec96553_3747_1_2524 g T a) (ec96553_3747_1_2567 g T a))

theorem ec96553_3747_1_4164 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_224 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1079 ec96553_3747_1_1522) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3982 g T a (ec96553_3747_1_2680 g T a ec96553_3747_1_793 (ec96553_3747_1_762 g T) (ec96553_3747_1_2634 g T a) (ec96553_3747_1_2815 g T a))

theorem ec96553_3747_1_4167 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 1711857667)) ec96553_3747_1_944) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_944 Bool.true (nat_lit 1711857667) (ec96553_3747_1_4125 g T a)

theorem ec96553_3747_1_4169 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 430192639)) ec96553_3747_1_1515) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1515 Bool.false (nat_lit 430192639) (ec96553_3747_1_4149 g T a)

theorem ec96553_3747_1_4173 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1562 ec96553_3747_1_2215) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1562 ec96553_3747_1_2215 Bool.false Bool.false (ec96553_3747_1_4150 g T a)

theorem ec96553_3747_1_4176 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 4) ec96553_3747_1_1330) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2780 g T a (ec96553_3747_1_83 g) ec96553_3747_1_1330 (nat_lit 4) (ec96553_3747_1_4146 g T a)

theorem ec96553_3747_1_4190 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1790 ec96553_3747_1_750) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4157 g T a (ec96553_3747_1_2726 g T hT)

theorem ec96553_3747_1_4193 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_1013 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_974 ec96553_3747_1_1013) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_974 ec96553_3747_1_1013 Bool.true Bool.false (ec96553_3747_1_4167 g T a)

theorem ec96553_3747_1_4198 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2275 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1548 ec96553_3747_1_2275) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1548 ec96553_3747_1_2275 Bool.false Bool.false (ec96553_3747_1_4169 g T a)

theorem ec96553_3747_1_4199 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_222 g T) ec96553_3747_1_89) (Nat.add ec96553_3747_1_1596 ec96553_3747_1_1448) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3052 g T a (ec96553_3747_1_3777 g T a)

theorem ec96553_3747_1_4206 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_2030) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_2030 Bool.false (nat_lit 131071) (ec96553_3747_1_4190 g T hT a)

theorem ec96553_3747_1_4207 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2026 ec96553_3747_1_2047) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3671 g T a (ec96553_3747_1_3147 g T a)

theorem ec96553_3747_1_4211 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_464 g) ec96553_3747_1_1377 → @Eq.{1} Real (ec96553_3747_1_464 g) (ec96553_3747_1_155 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1355 ec96553_3747_1_1377) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a (ec96553_3747_1_155 g) (ec96553_3747_1_464 g) ec96553_3747_1_1355 ec96553_3747_1_1377 (ec96553_3747_1_4176 g T a)

theorem ec96553_3747_1_4229 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_1922 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2037 ec96553_3747_1_1922) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_2037 ec96553_3747_1_1922 Bool.false Bool.false (ec96553_3747_1_4206 g T hT a)

theorem ec96553_3747_1_4233 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1564 ec96553_3747_1_1362) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4159 g T a (ec96553_3747_1_2819 g T hT)

theorem ec96553_3747_1_4237 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_462 g) (ec96553_3747_1_91 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1340 ec96553_3747_1_1313) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3434 g T a (ec96553_3747_1_3453 g T a)

theorem ec96553_3747_1_4238 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1335 ec96553_3747_1_1541) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2578 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) ec96553_3747_1_1335 ec96553_3747_1_1541 (ec96553_3747_1_2565 g T a ec96553_3747_1_697 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2499 g T a) (ec96553_3747_1_2810 g T a)) (ec96553_3747_1_4119 g T a)

theorem ec96553_3747_1_4239 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1335 ec96553_3747_1_1541) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4238 g T a (ec96553_3747_1_910 g T a)

theorem ec96553_3747_1_4253 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_2020) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_2020 Bool.false (nat_lit 131071) (ec96553_3747_1_4233 g T hT a)

theorem ec96553_3747_1_4255 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1340 ec96553_3747_1_1313) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4237 g T a (ec96553_3747_1_2657 g)

theorem ec96553_3747_1_4275 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2033 ec96553_3747_1_2296) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_2033 ec96553_3747_1_2296 Bool.false Bool.false (ec96553_3747_1_4253 g T hT a)

theorem ec96553_3747_1_4279 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1891) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1891 Bool.false (nat_lit 524287) (ec96553_3747_1_4255 g T a)

theorem ec96553_3747_1_4283 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1724 ec96553_3747_1_1774) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3566 g T a (ec96553_3747_1_3410 g T a)

theorem ec96553_3747_1_4284 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_826 ec96553_3747_1_887) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3517 g T a (ec96553_3747_1_3446 g T a)

theorem ec96553_3747_1_4285 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_154 T) ec96553_3747_1_1291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_924 g) (ec96553_3747_1_154 T)) (Nat.add ec96553_3747_1_1267 ec96553_3747_1_1291) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2784 g T a (ec96553_3747_1_924 g) (ec96553_3747_1_154 T) ec96553_3747_1_1267 ec96553_3747_1_1291 (ec96553_3747_1_4259 g T a)

theorem ec96553_3747_1_4288 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1301 ec96553_3747_1_1344) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3578 g T a (ec96553_3747_1_3397 g T a)

theorem ec96553_3747_1_4289 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1301 ec96553_3747_1_1344) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4288 g T a (ec96553_3747_1_368 g)

theorem ec96553_3747_1_4305 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_541 g T a) ec96553_3747_1_217) (Nat.add ec96553_3747_1_1497 ec96553_3747_1_936) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2911 g T a (ec96553_3747_1_4096 g T a)

theorem ec96553_3747_1_4308 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_106 g) (ec96553_3747_1_464 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1386 ec96553_3747_1_1599) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4071 g T a (ec96553_3747_1_2928 g T a)

theorem ec96553_3747_1_4309 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1386 ec96553_3747_1_1599) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4308 g T a (ec96553_3747_1_523 g)

theorem ec96553_3747_1_4310 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2359 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1575 ec96553_3747_1_2359) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1575 ec96553_3747_1_2359 Bool.true Bool.false (ec96553_3747_1_4284 g T a)

theorem ec96553_3747_1_4312 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1893) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1893 Bool.false (nat_lit 524287) (ec96553_3747_1_4289 g T a)

theorem ec96553_3747_1_4315 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1455 ec96553_3747_1_1943) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3082 g T a (ec96553_3747_1_3917 g T a)

theorem ec96553_3747_1_4327 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_1052 g T) ec96553_3747_1_1857 → @Eq.{1} Real (ec96553_3747_1_1114 g T) (ec96553_3747_1_1052 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1234 ec96553_3747_1_1857) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2786 g T a (ec96553_3747_1_1114 g T) (ec96553_3747_1_1052 g T) ec96553_3747_1_1234 ec96553_3747_1_1857 (ec96553_3747_1_4293 g T a)

theorem ec96553_3747_1_4333 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_91 g) (ec96553_3747_1_154 T))) (Nat.add ec96553_3747_1_1324 ec96553_3747_1_1258) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3487 g T a (ec96553_3747_1_3543 g T a)

theorem ec96553_3747_1_4336 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_869 ec96553_3747_1_1676) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3405 g T a (ec96553_3747_1_3632 g T a)

theorem ec96553_3747_1_4337 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_869 ec96553_3747_1_1676) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4336 g T a (ec96553_3747_1_1121 g T a)

theorem ec96553_3747_1_4342 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 191)) ec96553_3747_1_2056) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2056 Bool.false (nat_lit 191) (ec96553_3747_1_4309 g T a)

theorem ec96553_3747_1_4345 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1455 ec96553_3747_1_1943) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4315 g T a (ec96553_3747_1_2664 g)

theorem ec96553_3747_1_4348 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 1)) ec96553_3747_1_1970) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1970 Bool.true (nat_lit 1) (ec96553_3747_1_4337 g T a)

theorem ec96553_3747_1_4356 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_395 g T) ec96553_3747_1_871 → @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1868 ec96553_3747_1_871) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a (ec96553_3747_1_294 g T) (ec96553_3747_1_395 g T) ec96553_3747_1_1868 ec96553_3747_1_871 (ec96553_3747_1_4333 g T a)

theorem ec96553_3747_1_4372 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2203) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_2203 Bool.false (nat_lit 524287) (ec96553_3747_1_4345 g T a)

theorem ec96553_3747_1_4377 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1409 ec96553_3747_1_1162) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3372 g T a (ec96553_3747_1_3743 g T a)

theorem ec96553_3747_1_4378 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_1875 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1992 ec96553_3747_1_1875) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1992 ec96553_3747_1_1875 Bool.true Bool.false (ec96553_3747_1_4348 g T a)

theorem ec96553_3747_1_4395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18780455104) ec96553_3747_1_839 (Nat.add (Nat.add ec96553_3747_1_2793 ec96553_3747_1_2797) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec96553_3747_1_1360) ec96553_3747_1_1244)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (Nat.add ec96553_3747_1_2793 ec96553_3747_1_2797) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_997 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3768 g T a (ec96553_3747_1_3379 g T a)

theorem ec96553_3747_1_4396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 18780455104) ec96553_3747_1_839 (Nat.add (Nat.add ec96553_3747_1_2793 ec96553_3747_1_2797) (Nat.mul (Nat.succ (nat_lit 5)) (Nat.add (Nat.mul (nat_lit 2) ec96553_3747_1_1360) ec96553_3747_1_1244)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (Nat.add ec96553_3747_1_2793 ec96553_3747_1_2797) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_997 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4395 g T a (nat_lit 5)

theorem ec96553_3747_1_4397 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (Nat.add ec96553_3747_1_2793 ec96553_3747_1_2797) s → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_997 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4396 g T a (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_4398 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)) (Nat.add ec96553_3747_1_2793 ec96553_3747_1_2797) Bool.true → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_997 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4397 g T a Bool.true

theorem ec96553_3747_1_4399 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) ec96553_3747_1_98 ec96553_3747_1_1133 → @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1870 ec96553_3747_1_1133) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_1870 ec96553_3747_1_1133 (ec96553_3747_1_4377 g T a)

theorem ec96553_3747_1_4402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1604 ec96553_3747_1_1042) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3987 g T a (ec96553_3747_1_3141 g T a)

theorem ec96553_3747_1_4403 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1604 ec96553_3747_1_1042) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4402 g T a ec96553_3747_1_338

theorem ec96553_3747_1_4405 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2315 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2209 ec96553_3747_1_2315) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2209 ec96553_3747_1_2315 Bool.false Bool.true (ec96553_3747_1_4372 g T a)

theorem ec96553_3747_1_4416 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.mul (Nat.succ (nat_lit 12976127)) ec96553_3747_1_1954) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2570 g T a ec96553_3747_1_1954 Bool.false (nat_lit 12976127) (ec96553_3747_1_4403 g T a)

theorem ec96553_3747_1_4423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_1708 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1961 ec96553_3747_1_1708) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_1961 ec96553_3747_1_1708 Bool.false Bool.false (ec96553_3747_1_4416 g T a)

theorem ec96553_3747_1_4432 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_484 ec96553_3747_1_1064 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1043 g T a) ec96553_3747_1_484) (Nat.add ec96553_3747_1_1122 ec96553_3747_1_1064) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2784 g T a (ec96553_3747_1_1043 g T a) ec96553_3747_1_484 ec96553_3747_1_1122 ec96553_3747_1_1064 (ec96553_3747_1_4419 g T a)

theorem ec96553_3747_1_4434 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_830 g T a) ec96553_3747_1_484) ec96553_3747_1_1917 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1043 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_830 g T a) ec96553_3747_1_484) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1139 ec96553_3747_1_1917) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2777 g T a (ec96553_3747_1_1043 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_830 g T a) ec96553_3747_1_484) ec96553_3747_1_1139 ec96553_3747_1_1917 (ec96553_3747_1_4418 g T a)

theorem ec96553_3747_1_4435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1685 ec96553_3747_1_1758) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3736 g T a (ec96553_3747_1_3511 g T a)

theorem ec96553_3747_1_4444 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_999 ec96553_3747_1_1382) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3977 g T a (ec96553_3747_1_3273 g T a)

theorem ec96553_3747_1_4445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_999 ec96553_3747_1_1382) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4444 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_3747_1_4452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1331 g T) (ec96553_3747_1_1191 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1212 ec96553_3747_1_1244) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3696 g T a (ec96553_3747_1_3597 g T a)

theorem ec96553_3747_1_4455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1353 ec96553_3747_1_1047) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3384 g T a (ec96553_3747_1_3898 g T a)

theorem ec96553_3747_1_4457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1043 g T a) ec96553_3747_1_484) ec96553_3747_1_1692 → @LE.le.{0} Real Real.instLE (ec96553_3747_1_1220 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1043 g T a) ec96553_3747_1_484) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1086 ec96553_3747_1_1692) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2777 g T a (ec96553_3747_1_1220 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1043 g T a) ec96553_3747_1_484) ec96553_3747_1_1086 ec96553_3747_1_1692 (ec96553_3747_1_4429 g T a)

theorem ec96553_3747_1_4467 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_395 g T) (ec96553_3747_1_713 g))) (Nat.add ec96553_3747_1_867 ec96553_3747_1_1413) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4132 g T a (ec96553_3747_1_3169 g T a)

theorem ec96553_3747_1_4468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 517996543)) ec96553_3747_1_1799) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1799 Bool.false (nat_lit 517996543) (ec96553_3747_1_4445 g T a)

theorem ec96553_3747_1_4478 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164)) (Nat.add ec96553_3747_1_1390 ec96553_3747_1_904) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3254 g T a (ec96553_3747_1_4049 g T a)

theorem ec96553_3747_1_4485 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_979 g T) ec96553_3747_1_1534 → @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1768 ec96553_3747_1_1534) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a (ec96553_3747_1_916 g T) (ec96553_3747_1_979 g T) ec96553_3747_1_1768 ec96553_3747_1_1534 (ec96553_3747_1_4467 g T a)

theorem ec96553_3747_1_4489 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1109 ec96553_3747_1_1282) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3868 g T a (ec96553_3747_1_3499 g T a)

theorem ec96553_3747_1_4493 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2302 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1814 ec96553_3747_1_2302) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_1814 ec96553_3747_1_2302 Bool.false Bool.false (ec96553_3747_1_4468 g T a)

theorem ec96553_3747_1_4498 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (ec96553_3747_1_997 g T a) ec96553_3747_1_1353 → @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1765 ec96553_3747_1_1353) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2711 g T a (ec96553_3747_1_907 g T a) (ec96553_3747_1_997 g T a) ec96553_3747_1_1765 ec96553_3747_1_1353 (ec96553_3747_1_4478 g T a)

theorem ec96553_3747_1_4500 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec96553_3747_1_468) (Nat.mul (nat_lit 1) ec96553_3747_1_1028) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2779 g T a ec96553_3747_1_468 ec96553_3747_1_1028 (nat_lit 1) (ec96553_3747_1_4474 g T a)

theorem ec96553_3747_1_4501 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_89 ec96553_3747_1_1448 → @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1048 ec96553_3747_1_1448) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_1048 ec96553_3747_1_1448 (ec96553_3747_1_4473 g T a)

theorem ec96553_3747_1_4503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_799 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_926 ec96553_3747_1_1582) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3267 g T a (ec96553_3747_1_4102 g T a)

theorem ec96553_3747_1_4504 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1109 ec96553_3747_1_1282) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4489 g T a (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_4511 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) ec96553_3747_1_468 ec96553_3747_1_1028 → @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1008 ec96553_3747_1_1028) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a ec96553_3747_1_164 ec96553_3747_1_468 ec96553_3747_1_1008 ec96553_3747_1_1028 (ec96553_3747_1_4497 g T a)

theorem ec96553_3747_1_4513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_222 g T) (ec96553_3747_1_1114 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1597 ec96553_3747_1_1249) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3053 g T a (ec96553_3747_1_4295 g T a)

theorem ec96553_3747_1_4515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_1778) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1778 Bool.false (nat_lit 51904511) (ec96553_3747_1_4504 g T a)

theorem ec96553_3747_1_4527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_916 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1768 ec96553_3747_1_1534) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4485 g T a (ec96553_3747_1_2680 g T a ec96553_3747_1_807 (ec96553_3747_1_979 g T) (ec96553_3747_1_2645 g T a) (ec96553_3747_1_2670 g T a))

theorem ec96553_3747_1_4528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_1011) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2778 g T a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_3747_1_164 (nat_lit 0) ec96553_3747_1_1011 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_3747_1_2773 g T a)) (ec96553_3747_1_4496 g T a)

theorem ec96553_3747_1_4529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add (nat_lit 0) ec96553_3747_1_1011) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4528 g T a OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec96553_3747_1_4530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1723 ec96553_3747_1_1647) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_3631 g T a (ec96553_3747_1_3846 g T hT a)

theorem ec96553_3747_1_4531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_1716 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1802 ec96553_3747_1_1716) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_1802 ec96553_3747_1_1716 Bool.false Bool.false (ec96553_3747_1_4515 g T a)

theorem ec96553_3747_1_4536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_830 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_606 g T) (ec96553_3747_1_404 g a)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1535 ec96553_3747_1_2083) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3467 g T a (ec96553_3747_1_4027 g T a)

theorem ec96553_3747_1_4539 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1978 ec96553_3747_1_2002) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3817 g T a (ec96553_3747_1_3676 g T a)

theorem ec96553_3747_1_4541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1203 ec96553_3747_1_1156) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3776 g T a (ec96553_3747_1_3740 g T a)

theorem ec96553_3747_1_4546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1203 ec96553_3747_1_1156) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4541 g T a ec96553_3747_1_221

theorem ec96553_3747_1_4548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_404 g a) (ec96553_3747_1_358 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1567 ec96553_3747_1_1321) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3287 g T a (ec96553_3747_1_4185 g T a)

theorem ec96553_3747_1_4549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1874 ec96553_3747_1_1987) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3208 g T a (ec96553_3747_1_4239 g T a)

theorem ec96553_3747_1_4551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 20801)) ec96553_3747_1_1022) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_1022 Bool.true (nat_lit 20801) (ec96553_3747_1_4529 g T a)

theorem ec96553_3747_1_4552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_642 g) (ec96553_3747_1_510 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1433 ec96553_3747_1_1495) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3887 g T a (ec96553_3747_1_3616 g T a)

theorem ec96553_3747_1_4553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1433 ec96553_3747_1_1495) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4552 g T a (ec96553_3747_1_1759 g)

theorem ec96553_3747_1_4559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_1771) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1771 Bool.false (nat_lit 51904511) (ec96553_3747_1_4546 g T a)

theorem ec96553_3747_1_4561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2069 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1083 ec96553_3747_1_2069) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_1083 ec96553_3747_1_2069 Bool.true Bool.false (ec96553_3747_1_4551 g T a)

theorem ec96553_3747_1_4562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2008) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2008 Bool.false (nat_lit 63) (ec96553_3747_1_4553 g T a)

theorem ec96553_3747_1_4564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1768 ec96553_3747_1_1534) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4527 g T a (ec96553_3747_1_2819 g T hT)

theorem ec96553_3747_1_4570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_1733 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1782 ec96553_3747_1_1733) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_1782 ec96553_3747_1_1733 Bool.false Bool.false (ec96553_3747_1_4559 g T a)

theorem ec96553_3747_1_4574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_606 g T) (ec96553_3747_1_254 g T ec96553_3747_1_89) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1559 ec96553_3747_1_2074) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3385 g T a (ec96553_3747_1_4199 g T a)

theorem ec96553_3747_1_4575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_933 ec96553_3747_1_1270) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4053 g T a (ec96553_3747_1_3541 g T a)

theorem ec96553_3747_1_4578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_933 ec96553_3747_1_1270) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4575 g T a (ec96553_3747_1_2139 T hT)

theorem ec96553_3747_1_4586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2170) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_2170 Bool.false (nat_lit 524287) (ec96553_3747_1_4564 g T hT a)

theorem ec96553_3747_1_4587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_1872 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2022 ec96553_3747_1_1872) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2022 ec96553_3747_1_1872 Bool.false Bool.false (ec96553_3747_1_4562 g T a)

theorem ec96553_3747_1_4589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1124 ec96553_3747_1_1105) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3826 g T a (ec96553_3747_1_3836 g T a)

theorem ec96553_3747_1_4594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1124 ec96553_3747_1_1105) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4589 g T a ec96553_3747_1_1050

theorem ec96553_3747_1_4599 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1704) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1704 Bool.false (nat_lit 524287) (ec96553_3747_1_4578 g T hT a)

theorem ec96553_3747_1_4600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1992 ec96553_3747_1_1875) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4378 g T a (ec96553_3747_1_3150 g T a)

theorem ec96553_3747_1_4607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2091 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2173 ec96553_3747_1_2091) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2173 ec96553_3747_1_2091 Bool.false Bool.false (ec96553_3747_1_4586 g T hT a)

theorem ec96553_3747_1_4610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_1699) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1699 Bool.false (nat_lit 51904511) (ec96553_3747_1_4594 g T a)

theorem ec96553_3747_1_4614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2135 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1722 ec96553_3747_1_2135) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_1722 ec96553_3747_1_2135 Bool.false Bool.false (ec96553_3747_1_4610 g T a)

theorem ec96553_3747_1_4641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1113 g) (ec96553_3747_1_91 g))) (Nat.add ec96553_3747_1_1470 ec96553_3747_1_1367) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3762 g T a (ec96553_3747_1_4073 g T a)

theorem ec96553_3747_1_4646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (ec96553_3747_1_1221 g) ec96553_3747_1_1421 → @Eq.{1} Real (ec96553_3747_1_1221 g) (ec96553_3747_1_1170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1959 ec96553_3747_1_1421) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2783 g T a (ec96553_3747_1_1170 g) (ec96553_3747_1_1221 g) ec96553_3747_1_1959 ec96553_3747_1_1421 (ec96553_3747_1_4641 g T a)

theorem ec96553_3747_1_4651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1567 ec96553_3747_1_1321) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4548 g T a (ec96553_3747_1_3023 g a)

theorem ec96553_3747_1_4660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1994 ec96553_3747_1_1939) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3850 g T a (ec96553_3747_1_4117 g T a)

theorem ec96553_3747_1_4661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_1997) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_1997 Bool.false (nat_lit 63) (ec96553_3747_1_4651 g T a)

theorem ec96553_3747_1_4668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2672 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_558 g T a) ec96553_3747_1_497) (Nat.add ec96553_3747_1_964 ec96553_3747_1_1020) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4020 g T a (ec96553_3747_1_3971 g T a)

theorem ec96553_3747_1_4670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2293 ec96553_3747_1_2320) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2293 ec96553_3747_1_2320 Bool.false Bool.false (ec96553_3747_1_4660 g T a)

theorem ec96553_3747_1_4673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2068 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2016 ec96553_3747_1_2068) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2016 ec96553_3747_1_2068 Bool.false Bool.false (ec96553_3747_1_4661 g T a)

theorem ec96553_3747_1_4677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_904 ec96553_3747_1_1004) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4099 g T a (ec96553_3747_1_3931 g T a)

theorem ec96553_3747_1_4679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_904 ec96553_3747_1_1004) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4677 g T a ec96553_3747_1_586

theorem ec96553_3747_1_4686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 1720246271)) ec96553_3747_1_1614) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1614 Bool.false (nat_lit 1720246271) (ec96553_3747_1_4679 g T a)

theorem ec96553_3747_1_4691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1765 ec96553_3747_1_1353) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4498 g T a (ec96553_3747_1_3341 g T a)

theorem ec96553_3747_1_4693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1765 ec96553_3747_1_1353) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4691 g T a (ec96553_3747_1_910 g T a)

theorem ec96553_3747_1_4696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_1909 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1618 ec96553_3747_1_1909) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_1618 ec96553_3747_1_1909 Bool.false Bool.false (ec96553_3747_1_4686 g T a)

theorem ec96553_3747_1_4700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 3)) ec96553_3747_1_2129) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_2129 Bool.false (nat_lit 3) (ec96553_3747_1_4693 g T a)

theorem ec96553_3747_1_4706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1668 ec96553_3747_1_2228) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3853 g T a (ec96553_3747_1_4283 g T a)

theorem ec96553_3747_1_4712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_830 g T a) ec96553_3747_1_484) (Nat.add ec96553_3747_1_1543 ec96553_3747_1_1064) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3462 g T a (ec96553_3747_1_4500 g T a)

theorem ec96553_3747_1_4720 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_464 g) (ec96553_3747_1_155 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1355 ec96553_3747_1_1377) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4211 g T a (ec96553_3747_1_4022 g T a)

theorem ec96553_3747_1_4721 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1355 ec96553_3747_1_1377) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4720 g T a (ec96553_3747_1_367 g)

theorem ec96553_3747_1_4726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1961 ec96553_3747_1_1708) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4423 g T a (ec96553_3747_1_3684 g T a)

theorem ec96553_3747_1_4729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1870 ec96553_3747_1_1133) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4399 g T a (ec96553_3747_1_3792 g T a)

theorem ec96553_3747_1_4733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1870 ec96553_3747_1_1133) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4729 g T a ec96553_3747_1_338

theorem ec96553_3747_1_4735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 191)) ec96553_3747_1_1934) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_1934 Bool.false (nat_lit 191) (ec96553_3747_1_4721 g T a)

theorem ec96553_3747_1_4737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1242 ec96553_3747_1_1787) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3640 g T a (ec96553_3747_1_4455 g T a)

theorem ec96553_3747_1_4740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1242 ec96553_3747_1_1787) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4737 g T a (ec96553_3747_1_1119 g T a)

theorem ec96553_3747_1_4748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_974 ec96553_3747_1_1013) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4193 g T a (ec96553_3747_1_4129 g T a)

theorem ec96553_3747_1_4749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_2124) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_2124 Bool.false (nat_lit 51904511) (ec96553_3747_1_4733 g T a)

theorem ec96553_3747_1_4756 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2109) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_2109 Bool.false (nat_lit 7) (ec96553_3747_1_4740 g T a)

theorem ec96553_3747_1_4766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2142 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2119 ec96553_3747_1_2142) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2119 ec96553_3747_1_2142 Bool.false Bool.false (ec96553_3747_1_4756 g T a)

theorem ec96553_3747_1_4774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_584 g T a) (ec96553_3747_1_629 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1000 ec96553_3747_1_1853) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4063 g T a (ec96553_3747_1_4305 g T a)

theorem ec96553_3747_1_4776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1000 ec96553_3747_1_1853) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4774 g T a (ec96553_3747_1_1121 g T a)

theorem ec96553_3747_1_4786 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2099) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_2099 Bool.true (nat_lit 7) (ec96553_3747_1_4776 g T a)

theorem ec96553_3747_1_4792 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1048 ec96553_3747_1_1448) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4501 g T a (ec96553_3747_1_3777 g T a)

theorem ec96553_3747_1_4793 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1048 ec96553_3747_1_1448) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4792 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_3747_1_4796 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_1911 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2104 ec96553_3747_1_1911) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2104 ec96553_3747_1_1911 Bool.true Bool.false (ec96553_3747_1_4786 g T a)

theorem ec96553_3747_1_4798 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_395 g T) (ec96553_3747_1_294 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1868 ec96553_3747_1_871) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4356 g T a (ec96553_3747_1_4088 g T a)

theorem ec96553_3747_1_4805 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 6079)) ec96553_3747_1_1852) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_1852 Bool.false (nat_lit 6079) (ec96553_3747_1_4793 g T a)

theorem ec96553_3747_1_4807 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1868 ec96553_3747_1_871) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4798 g T a (ec96553_3747_1_2726 g T hT)

theorem ec96553_3747_1_4812 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_924 g) (ec96553_3747_1_154 T)) (Nat.add ec96553_3747_1_1267 ec96553_3747_1_1291) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4285 g T a (ec96553_3747_1_4223 g T a)

theorem ec96553_3747_1_4814 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LT.lt.{0} Real Real.instLT (ec96553_3747_1_1365 g T) (ec96553_3747_1_1220 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1399 ec96553_3747_1_1098) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4011 g T a (ec96553_3747_1_4430 g T a)

theorem ec96553_3747_1_4816 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2086) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_2086 Bool.false (nat_lit 524287) (ec96553_3747_1_4807 g T hT a)

theorem ec96553_3747_1_4830 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1666 ec96553_3747_1_2191) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_3927 g T a (ec96553_3747_1_4530 g T hT a)

theorem ec96553_3747_1_4831 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2114 ec96553_3747_1_2276) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3773 g T a (ec96553_3747_1_4600 g T a)

theorem ec96553_3747_1_4832 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1562 ec96553_3747_1_2215) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4173 g T a (ec96553_3747_1_4435 g T a)

theorem ec96553_3747_1_4833 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2341 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2310 ec96553_3747_1_2341) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_2310 ec96553_3747_1_2341 Bool.false Bool.false (ec96553_3747_1_4832 g T a)

theorem ec96553_3747_1_4835 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2422 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2428 ec96553_3747_1_2422) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_2428 ec96553_3747_1_2422 Bool.true Bool.false (ec96553_3747_1_4831 g T a)

theorem ec96553_3747_1_4856 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1548 ec96553_3747_1_2275) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4198 g T a (ec96553_3747_1_4549 g T a)

theorem ec96553_3747_1_4863 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1221 g) (ec96553_3747_1_1170 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1959 ec96553_3747_1_1421) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4646 g T a (ec96553_3747_1_3900 g T a)

theorem ec96553_3747_1_4874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_781 g T) (ec96553_3747_1_803 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1067 ec96553_3747_1_1643) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3906 g T a (ec96553_3747_1_4668 g T a)

theorem ec96553_3747_1_4882 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1959 ec96553_3747_1_1421) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4863 g T a (ec96553_3747_1_2836 g)

theorem ec96553_3747_1_4887 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2773 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1043 g T a) ec96553_3747_1_484) (Nat.add ec96553_3747_1_1122 ec96553_3747_1_1064) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4432 g T a (ec96553_3747_1_4500 g T a)

theorem ec96553_3747_1_4888 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1083 ec96553_3747_1_2069) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4561 g T a (ec96553_3747_1_4342 g T a)

theorem ec96553_3747_1_4891 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2205) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2205 Bool.false (nat_lit 63) (ec96553_3747_1_4882 g T a)

theorem ec96553_3747_1_4898 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2153 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2211 ec96553_3747_1_2153) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2211 ec96553_3747_1_2153 Bool.false Bool.false (ec96553_3747_1_4891 g T a)

theorem ec96553_3747_1_4901 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1008 ec96553_3747_1_1028) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4511 g T a (ec96553_3747_1_4474 g T a)

theorem ec96553_3747_1_4902 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1008 ec96553_3747_1_1028) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4901 g T a ec96553_3747_1_586

theorem ec96553_3747_1_4903 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1657 ec96553_3747_1_2266) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3874 g T a (ec96553_3747_1_4726 g T a)

theorem ec96553_3747_1_4904 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 20801)) ec96553_3747_1_1652) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_1652 Bool.false (nat_lit 20801) (ec96553_3747_1_4902 g T a)

theorem ec96553_3747_1_4905 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2355 ec96553_3747_1_2317) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_2355 ec96553_3747_1_2317 Bool.false Bool.false (ec96553_3747_1_4903 g T a)

theorem ec96553_3747_1_4909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2293 ec96553_3747_1_2320) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4670 g T a (ec96553_3747_1_4207 g T a)

theorem ec96553_3747_1_4910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_1940 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1667 ec96553_3747_1_1940) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_1667 ec96553_3747_1_1940 Bool.false Bool.false (ec96553_3747_1_4904 g T a)

theorem ec96553_3747_1_4912 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1814 ec96553_3747_1_2302) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4493 g T a (ec96553_3747_1_4539 g T a)

theorem ec96553_3747_1_4915 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2483 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2399 ec96553_3747_1_2483) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2399 ec96553_3747_1_2483 Bool.false Bool.false (ec96553_3747_1_4912 g T a)

theorem ec96553_3747_1_4926 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1802 ec96553_3747_1_1716) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4531 g T a (ec96553_3747_1_4599 g T hT a)

theorem ec96553_3747_1_4930 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1618 ec96553_3747_1_1909) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4696 g T a (ec96553_3747_1_4312 g T a)

theorem ec96553_3747_1_4933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2362 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2236 ec96553_3747_1_2362) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2236 ec96553_3747_1_2362 Bool.false Bool.false (ec96553_3747_1_4930 g T a)

theorem ec96553_3747_1_4950 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_1043 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_830 g T a) ec96553_3747_1_484) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1139 ec96553_3747_1_1917) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4434 g T a (ec96553_3747_1_4712 g T a)

theorem ec96553_3747_1_4951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2104 ec96553_3747_1_1911) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4796 g T a (ec96553_3747_1_4279 g T a)

theorem ec96553_3747_1_4960 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1114 g T) (ec96553_3747_1_1052 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1234 ec96553_3747_1_1857) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4327 g T a (ec96553_3747_1_4812 g T a)

theorem ec96553_3747_1_4963 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1234 ec96553_3747_1_1857) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4960 g T a (ec96553_3747_1_2820 g T hT)

theorem ec96553_3747_1_4967 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.mul (Nat.succ (nat_lit 63)) ec96553_3747_1_2145) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2781 g T a ec96553_3747_1_2145 Bool.false (nat_lit 63) (ec96553_3747_1_4963 g T hT a)

theorem ec96553_3747_1_4971 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1722 ec96553_3747_1_2135) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4614 g T a (ec96553_3747_1_4749 g T a)

theorem ec96553_3747_1_4975 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_1575 ec96553_3747_1_2359) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4310 g T a (ec96553_3747_1_4856 g T a)

theorem ec96553_3747_1_4976 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2497 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2420 ec96553_3747_1_2497) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_2420 ec96553_3747_1_2497 Bool.true Bool.false (ec96553_3747_1_4975 g T a)

theorem ec96553_3747_1_4978 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2022 ec96553_3747_1_1872) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4587 g T a (ec96553_3747_1_4805 g T a)

theorem ec96553_3747_1_4982 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2173 ec96553_3747_1_2091) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4607 g T hT a (ec96553_3747_1_4816 g T hT a)

theorem ec96553_3747_1_4985 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2284 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2371 ec96553_3747_1_2284) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2371 ec96553_3747_1_2284 Bool.false Bool.true (ec96553_3747_1_4982 g T hT a)

theorem ec96553_3747_1_4994 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2119 ec96553_3747_1_2142) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4766 g T a (ec96553_3747_1_4700 g T a)

theorem ec96553_3747_1_4997 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_1220 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_1043 g T a) ec96553_3747_1_484) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1086 ec96553_3747_1_1692) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4457 g T a (ec96553_3747_1_4887 g T a)

theorem ec96553_3747_1_5004 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2310 ec96553_3747_1_2341) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4833 g T a (ec96553_3747_1_4706 g T a)

theorem ec96553_3747_1_5011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2209 ec96553_3747_1_2315) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4405 g T a (ec96553_3747_1_4951 g T a)

theorem ec96553_3747_1_5013 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2503 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2456 ec96553_3747_1_2503) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2456 ec96553_3747_1_2503 Bool.true Bool.true (ec96553_3747_1_5011 g T a)

theorem ec96553_3747_1_5019 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1930 ec96553_3747_1_2300) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4113 g T a (ec96553_3747_1_4971 g T a)

theorem ec96553_3747_1_5023 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2430 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2413 ec96553_3747_1_2430) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2413 ec96553_3747_1_2430 Bool.false Bool.false (ec96553_3747_1_5019 g T a)

theorem ec96553_3747_1_5029 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_1667 ec96553_3747_1_1940) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4910 g T a (ec96553_3747_1_4735 g T a)

theorem ec96553_3747_1_5030 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2278 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2254 ec96553_3747_1_2278) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2254 ec96553_3747_1_2278 Bool.false Bool.false (ec96553_3747_1_5029 g T a)

theorem ec96553_3747_1_5034 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2355 ec96553_3747_1_2317) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4905 g T a (ec96553_3747_1_4830 g T hT a)

theorem ec96553_3747_1_5036 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2594 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2509 ec96553_3747_1_2594) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_2509 ec96553_3747_1_2594 Bool.false Bool.true (ec96553_3747_1_5034 g T hT a)

theorem ec96553_3747_1_5041 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2399 ec96553_3747_1_2483) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4915 g T a (ec96553_3747_1_4909 g T a)

theorem ec96553_3747_1_5046 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2211 ec96553_3747_1_2153) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4898 g T a (ec96553_3747_1_4967 g T hT a)

theorem ec96553_3747_1_5050 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) ec96553_3747_1_2325 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2394 ec96553_3747_1_2325) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2785 g T a ec96553_3747_1_2394 ec96553_3747_1_2325 Bool.false Bool.false (ec96553_3747_1_5046 g T hT a)

theorem ec96553_3747_1_5058 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2236 ec96553_3747_1_2362) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4933 g T a (ec96553_3747_1_4994 g T a)

theorem ec96553_3747_1_5067 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2420 ec96553_3747_1_2497) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4976 g T a (ec96553_3747_1_5004 g T a)

theorem ec96553_3747_1_5070 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) ec96553_3747_1_2789 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2566 g T a) (Nat.add ec96553_3747_1_2639 ec96553_3747_1_2789) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2579 g T a ec96553_3747_1_2639 ec96553_3747_1_2789 Bool.true Bool.true (ec96553_3747_1_5067 g T a)

theorem ec96553_3747_1_5071 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2773 g T a) (Nat.add ec96553_3747_1_2254 ec96553_3747_1_2278) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5030 g T a (ec96553_3747_1_4978 g T a)

@[reducible] noncomputable def ec96553_4398_1_171 :
    Nat :=
  ec96553_4398_1_78 ec96553_4398_1_3

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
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

@[reducible] noncomputable def ec24948_3334_1_109 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_3334_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_3334_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) ec24948_3334_1_54

@[reducible] noncomputable def ec24948_3334_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_3334_1_1

@[reducible] noncomputable def ec24948_3334_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_3334_1_44

@[reducible] noncomputable def ec24948_3334_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec24948_3334_1_66

@[reducible] noncomputable def ec24948_3334_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_3334_1_13

@[reducible] noncomputable def ec24948_3334_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_3334_1_54

@[reducible] noncomputable def ec24948_3334_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_3334_1_52

@[reducible] noncomputable def ec24948_3334_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_24

@[reducible] noncomputable def ec24948_3334_1_120 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_3334_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_3334_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec24948_3334_1_52

@[reducible] noncomputable def ec24948_3334_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_55

@[reducible] noncomputable def ec24948_3334_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_45

@[reducible] noncomputable def ec24948_3334_1_124 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_3334_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_3334_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec24948_3334_1_33

@[reducible] noncomputable def ec24948_3334_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec24948_3334_1_74

@[reducible] noncomputable def ec24948_3334_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec24948_3334_1_33

@[reducible] noncomputable def ec24948_3334_1_130 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_3334_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_3334_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec24948_3334_1_13

@[reducible] noncomputable def ec24948_3334_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_3334_1_14

@[reducible] noncomputable def ec24948_3334_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_121

@[reducible] noncomputable def ec24948_3334_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_3334_1_111

@[reducible] noncomputable def ec24948_3334_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) ec24948_3334_1_104

@[reducible] noncomputable def ec24948_3334_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) ec24948_3334_1_115

@[reducible] noncomputable def ec24948_3334_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec24948_3334_1_102

@[reducible] noncomputable def ec24948_3334_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_3334_1_108

@[reducible] noncomputable def ec24948_3334_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_3334_1_116

@[reducible] noncomputable def ec24948_3334_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_3334_1_133

@[reducible] noncomputable def ec24948_3334_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec24948_3334_1_114

@[reducible] noncomputable def ec24948_3334_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_117

@[reducible] noncomputable def ec24948_3334_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_3334_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_3334_1_127

@[reducible] noncomputable def ec24948_3334_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_3334_1_112

@[reducible] noncomputable def ec24948_3334_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_122

@[reducible] noncomputable def ec24948_3334_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec24948_3334_1_113

@[reducible] noncomputable def ec24948_3334_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_3334_1_175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_3334_1_175

@[reducible] noncomputable def ec24948_3334_1_225 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_181

@[reducible] noncomputable def ec24948_3334_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) ec24948_3334_1_162

@[reducible] noncomputable def ec24948_3334_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) ec24948_3334_1_177

@[reducible] noncomputable def ec24948_3334_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec24948_3334_1_185

@[reducible] noncomputable def ec24948_3334_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_161

@[reducible] noncomputable def ec24948_3334_1_250 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_191

@[reducible] noncomputable def ec24948_3334_1_258 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) ec24948_3334_1_171

@[reducible] noncomputable def ec24948_3334_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) ec24948_3334_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 673028) ec24948_3334_1_165

@[reducible] noncomputable def ec24948_3334_1_279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec24948_3334_1_178 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec24948_3334_1_178

@[reducible] noncomputable def ec24948_3334_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600001276917964800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600001276917964800) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553600001276917964800))

@[reducible] noncomputable def ec24948_3334_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec24948_3334_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec24948_3334_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

@[reducible] noncomputable def ec24948_3334_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45035996268736293342359322624000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45035996268736293342359322624000) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45035996268736293342359322624000))

@[reducible] noncomputable def ec24948_3334_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1752) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1752) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1752))

@[reducible] noncomputable def ec24948_3334_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553600000276917964500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553600000276917964500) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553600000276917964500))

@[reducible] noncomputable def ec24948_3334_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

@[reducible] noncomputable def ec24948_3334_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_3334_1_116 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec24948_3334_1_116) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec24948_3334_1_116 ec24948_3334_1_87

@[reducible] noncomputable def ec24948_3334_1_338 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 673028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 673028) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 673028) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 673028))

@[reducible] noncomputable def ec24948_3334_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_225

@[reducible] noncomputable def ec24948_3334_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71629200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71629200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71629200) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71629200))

@[reducible] noncomputable def ec24948_3334_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_250

@[reducible] noncomputable def ec24948_3334_1_347 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_247

@[reducible] noncomputable def ec24948_3334_1_348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15866920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15866920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15866920) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15866920))

@[reducible] noncomputable def ec24948_3334_1_349 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec24948_3334_1_350 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

@[reducible] noncomputable def ec24948_3334_1_352 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397256) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397256) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397256) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1397256))

@[reducible] noncomputable def ec24948_3334_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec24948_3334_1_378 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_347

@[reducible] noncomputable def ec24948_3334_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_344

@[reducible] noncomputable def ec24948_3334_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_340

@[reducible] noncomputable def ec24948_3334_1_443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_385

@[reducible] noncomputable def ec24948_3334_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_391

@[reducible] noncomputable def ec24948_3334_1_447 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_378

@[reducible] noncomputable def ec24948_3334_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600001276917964800) ec24948_3334_1_447

@[reducible] noncomputable def ec24948_3334_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553600000276917964500) ec24948_3334_1_444

@[reducible] noncomputable def ec24948_3334_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45035996268736293342359322624000) ec24948_3334_1_443

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


