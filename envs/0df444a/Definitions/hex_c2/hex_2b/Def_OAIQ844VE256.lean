-- Prove2me | Definitions.hex_c2.hex_2b.Def_OAIQ844VE256
-- name    : OAIQ844VE256
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:20:19.00351+00:00
-- url     : https://prove2.me/theorems/c22b34ea-c0d1-5d17-90fb-6801920a7942
-- title:
--   Definitions bundle OAIQ844VE256 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 602 declarations of OpenAI's Lean: 217 definitions and 385 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_686_1_208` and 177 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE240`, `OAIQ844VE241`, `OAIQ844VE242` and `OAIQ844VE243` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE266` and `OAIQ844VE270`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_07.hex_f7.Def_OAIQ844VE240
import Definitions.hex_3b.hex_7e.Def_OAIQ844VE241
import Definitions.hex_37.hex_af.Def_OAIQ844VE242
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

theorem ec96553_3747_1_2918 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_947 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_809) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_809 (ec96553_3747_1_947 g T) (ec96553_3747_1_2662 g T a) (ec96553_3747_1_2842 g T a)

theorem ec96553_3747_1_2919 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_947 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_809) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_809 (ec96553_3747_1_947 g T) (ec96553_3747_1_2662 g T a) (ec96553_3747_1_2842 g T a)

theorem ec96553_3747_1_2965 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_1363 g T) ec96553_3747_1_1252 → @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1577 ec96553_3747_1_1252) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a (ec96553_3747_1_947 g T) (ec96553_3747_1_1363 g T) ec96553_3747_1_1577 ec96553_3747_1_1252 (ec96553_3747_1_2919 g T a)

theorem ec96553_3747_1_2988 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_784) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_784 ec96553_3747_1_85 (ec96553_3747_1_2652 g T a) (ec96553_3747_1_2917 g T a)

theorem ec96553_3747_1_2989 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_784) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_784 ec96553_3747_1_85 (ec96553_3747_1_2652 g T a) (ec96553_3747_1_2917 g T a)

theorem ec96553_3747_1_3006 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1268 ec96553_3747_1_1236) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2979 g T a (ec96553_3747_1_2657 g)

theorem ec96553_3747_1_3027 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1834) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1834 Bool.false (nat_lit 131071) (ec96553_3747_1_3006 g T a)

theorem ec96553_3747_1_3033 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_160 ec96553_3747_1_1461 → @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1552 ec96553_3747_1_1461) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2758 g T a ec96553_3747_1_85 ec96553_3747_1_160 ec96553_3747_1_1552 ec96553_3747_1_1461 (ec96553_3747_1_2988 g T a)

theorem ec96553_3747_1_3059 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_763) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_763 (ec96553_3747_1_559 g) (ec96553_3747_1_2641 g T a) (ec96553_3747_1_2987 g T a)

theorem ec96553_3747_1_3060 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_559 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_763) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_763 (ec96553_3747_1_559 g) (ec96553_3747_1_2641 g T a) (ec96553_3747_1_2987 g T a)

theorem ec96553_3747_1_3074 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_947 g T) (ec96553_3747_1_762 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1588 ec96553_3747_1_1571) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a (ec96553_3747_1_762 g T) (ec96553_3747_1_947 g T) ec96553_3747_1_1588 ec96553_3747_1_1571 (ec96553_3747_1_2752 g T a ec96553_3747_1_868 (ec96553_3747_1_762 g T) (ec96553_3747_1_2722 g T a) (ec96553_3747_1_2751 g T a)) (ec96553_3747_1_2918 g T a)

theorem ec96553_3747_1_3085 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1588 ec96553_3747_1_1571) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3074 g T a (ec96553_3747_1_2331 g T)

theorem ec96553_3747_1_3102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_559 g))) ec96553_3747_1_1542 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2765 g T a (ec96553_3747_1_559 g) ec96553_3747_1_1542 (ec96553_3747_1_3060 g T a)

theorem ec96553_3747_1_3105 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_246 g) ec96553_3747_1_1983 → @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1540 ec96553_3747_1_1983) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2758 g T a (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) ec96553_3747_1_1540 ec96553_3747_1_1983 (ec96553_3747_1_3059 g T a)

theorem ec96553_3747_1_3124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_593 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_755) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_755 (ec96553_3747_1_593 g) (ec96553_3747_1_2635 g T a) (ec96553_3747_1_3061 g T a)

theorem ec96553_3747_1_3126 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_593 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_755) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_755 (ec96553_3747_1_593 g) (ec96553_3747_1_2635 g T a) (ec96553_3747_1_3061 g T a)

theorem ec96553_3747_1_3128 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 3)) ec96553_3747_1_2095) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2095 Bool.false (nat_lit 3) (ec96553_3747_1_3085 g T a)

theorem ec96553_3747_1_3149 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1514 ec96553_3747_1_1482) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3131 g T a (ec96553_3747_1_2331 g T)

theorem ec96553_3747_1_3153 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_593 g) ec96553_3747_1_1511 → @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1542 ec96553_3747_1_1511) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a (ec96553_3747_1_576 g) (ec96553_3747_1_593 g) ec96553_3747_1_1542 ec96553_3747_1_1511 (ec96553_3747_1_3102 g T a)

theorem ec96553_3747_1_3191 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_713 g) ec96553_3747_1_1488 → @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1520 ec96553_3747_1_1488) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a (ec96553_3747_1_593 g) (ec96553_3747_1_713 g) ec96553_3747_1_1520 ec96553_3747_1_1488 (ec96553_3747_1_3124 g T a)

theorem ec96553_3747_1_3195 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 3)) ec96553_3747_1_2044) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_2044 Bool.false (nat_lit 3) (ec96553_3747_1_3149 g T a)

theorem ec96553_3747_1_3202 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_720) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_720 ec96553_3747_1_87 (ec96553_3747_1_2627 g T a) (ec96553_3747_1_3125 g T a)

theorem ec96553_3747_1_3213 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_800 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_648) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_648 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2492 g T a) (ec96553_3747_1_3164 g T a)

theorem ec96553_3747_1_3253 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1320 ec96553_3747_1_901) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3242 g T a (ec96553_3747_1_2393 g T)

theorem ec96553_3747_1_3255 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_164 ec96553_3747_1_893 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_1397 ec96553_3747_1_893) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2684 g T a (ec96553_3747_1_800 g T a) ec96553_3747_1_164 ec96553_3747_1_1397 ec96553_3747_1_893 (ec96553_3747_1_3213 g T a)

theorem ec96553_3747_1_3276 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_624) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_624 ec96553_3747_1_89 (ec96553_3747_1_2473 g T a) (ec96553_3747_1_3217 g T a)

theorem ec96553_3747_1_3282 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_713 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_706) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_706 (ec96553_3747_1_713 g) (ec96553_3747_1_2602 g T a) (ec96553_3747_1_3203 g T a)

theorem ec96553_3747_1_3286 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1714) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1714 Bool.false (nat_lit 131071) (ec96553_3747_1_3253 g T a)

theorem ec96553_3747_1_3311 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89)) (Nat.mul (nat_lit 10) ec96553_3747_1_1374) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2708 g T a ec96553_3747_1_89 ec96553_3747_1_1374 (nat_lit 10) (ec96553_3747_1_3276 g T a)

theorem ec96553_3747_1_3317 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_1633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1738 ec96553_3747_1_1633) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1738 ec96553_3747_1_1633 Bool.false Bool.false (ec96553_3747_1_3286 g T a)

theorem ec96553_3747_1_3342 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_997 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_613) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_613 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2449 g T a) (ec96553_3747_1_3268 g T a)

theorem ec96553_3747_1_3344 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_613) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_613 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2449 g T a) (ec96553_3747_1_3268 g T a)

theorem ec96553_3747_1_3365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_800 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_695) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_695 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2587 g T a) (ec96553_3747_1_3281 g T a)

theorem ec96553_3747_1_3366 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_800 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_695) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_695 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2587 g T a) (ec96553_3747_1_3281 g T a)

theorem ec96553_3747_1_3371 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) ec96553_3747_1_1155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1389 ec96553_3747_1_1155) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2706 g T a ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_1389 ec96553_3747_1_1155 (ec96553_3747_1_3311 g T a)

theorem ec96553_3747_1_3378 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1302 ec96553_3747_1_877) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3350 g T a (ec96553_3747_1_2598 g T a)

theorem ec96553_3747_1_3382 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_1037 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1351 ec96553_3747_1_1037) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2684 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_1351 ec96553_3747_1_1037 (ec96553_3747_1_3344 g T a)

theorem ec96553_3747_1_3387 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_907 g T a) ec96553_3747_1_1763 → @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1347 ec96553_3747_1_1763) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2691 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) ec96553_3747_1_1347 ec96553_3747_1_1763 (ec96553_3747_1_3342 g T a)

theorem ec96553_3747_1_3419 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2193 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1700 ec96553_3747_1_2193) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1700 ec96553_3747_1_2193 Bool.false Bool.false (ec96553_3747_1_3378 g T a)

theorem ec96553_3747_1_3420 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_164 ec96553_3747_1_921 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_1467 ec96553_3747_1_921) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2762 g T a (ec96553_3747_1_800 g T a) ec96553_3747_1_164 ec96553_3747_1_1467 ec96553_3747_1_921 (ec96553_3747_1_3365 g T a)

theorem ec96553_3747_1_3427 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_557 g T a) ec96553_3747_1_1586 → @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1475 ec96553_3747_1_1586) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2758 g T a (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) ec96553_3747_1_1475 ec96553_3747_1_1586 (ec96553_3747_1_3366 g T a)

theorem ec96553_3747_1_3431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_940 ec96553_3747_1_1206) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3389 g T a (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_3459 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 12976127)) ec96553_3747_1_1682) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1682 Bool.false (nat_lit 12976127) (ec96553_3747_1_3431 g T a)

theorem ec96553_3747_1_3474 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_1619 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1694 ec96553_3747_1_1619) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1694 ec96553_3747_1_1619 Bool.false Bool.false (ec96553_3747_1_3459 g T a)

theorem ec96553_3747_1_3488 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1148 ec96553_3747_1_1779) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3460 g T a (ec96553_3747_1_2664 g)

theorem ec96553_3747_1_3504 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_654) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_654 ec96553_3747_1_89 (ec96553_3747_1_2532 g T a) (ec96553_3747_1_3437 g T a)

theorem ec96553_3747_1_3505 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_654) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_654 ec96553_3747_1_89 (ec96553_3747_1_2532 g T a) (ec96553_3747_1_3437 g T a)

theorem ec96553_3747_1_3510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1100 ec96553_3747_1_969) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3502 g T a (ec96553_3747_1_1957 g)

theorem ec96553_3747_1_3516 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_2096) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_2096 Bool.false (nat_lit 131071) (ec96553_3747_1_3488 g T a)

theorem ec96553_3747_1_3524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1660) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1660 Bool.false (nat_lit 131071) (ec96553_3747_1_3510 g T a)

theorem ec96553_3747_1_3547 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_154 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_535) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_535 (ec96553_3747_1_154 T) (ec96553_3747_1_2391 g T a) (ec96553_3747_1_3492 g T a)

theorem ec96553_3747_1_3552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_89)) ec96553_3747_1_1445 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2765 g T a ec96553_3747_1_89 ec96553_3747_1_1445 (ec96553_3747_1_3504 g T a)

theorem ec96553_3747_1_3553 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_3747_1_89) (Nat.mul (nat_lit 2) ec96553_3747_1_1445) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2767 g T a ec96553_3747_1_89 ec96553_3747_1_1445 (nat_lit 2) (ec96553_3747_1_3504 g T a)

theorem ec96553_3747_1_3554 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_89)) (Nat.mul (nat_lit 10) ec96553_3747_1_1436) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2760 g T a ec96553_3747_1_89 ec96553_3747_1_1436 (nat_lit 10) (ec96553_3747_1_3505 g T a)

theorem ec96553_3747_1_3559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2272 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2102 ec96553_3747_1_2272) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_2102 ec96553_3747_1_2272 Bool.false Bool.true (ec96553_3747_1_3516 g T a)

theorem ec96553_3747_1_3567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2195 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1672 ec96553_3747_1_2195) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1672 ec96553_3747_1_2195 Bool.false Bool.false (ec96553_3747_1_3524 g T a)

theorem ec96553_3747_1_3568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_997 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_627) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_627 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2512 g T a) (ec96553_3747_1_3503 g T a)

theorem ec96553_3747_1_3570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_997 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_627) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_627 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2512 g T a) (ec96553_3747_1_3503 g T a)

theorem ec96553_3747_1_3589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1407 ec96553_3747_1_1517) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3565 g T a (ec96553_3747_1_2598 g T a)

theorem ec96553_3747_1_3593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1191 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_508) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_508 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2337 g T a) (ec96553_3747_1_3540 g T a)

theorem ec96553_3747_1_3601 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) ec96553_3747_1_1176 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1456 ec96553_3747_1_1176) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2756 g T a ec96553_3747_1_162 ec96553_3747_1_93 ec96553_3747_1_1456 ec96553_3747_1_1176 (ec96553_3747_1_3554 g T a)

theorem ec96553_3747_1_3602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_87 ec96553_3747_1_1507 → @Eq.{1} Real ec96553_3747_1_87 ec96553_3747_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1445 ec96553_3747_1_1507) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a ec96553_3747_1_134 ec96553_3747_1_87 ec96553_3747_1_1445 ec96553_3747_1_1507 (ec96553_3747_1_3552 g T a)

theorem ec96553_3747_1_3612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_1081 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1416 ec96553_3747_1_1081) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2762 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T) ec96553_3747_1_1416 ec96553_3747_1_1081 (ec96553_3747_1_3570 g T a)

theorem ec96553_3747_1_3613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_907 g T a) ec96553_3747_1_1835 → @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1425 ec96553_3747_1_1835) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2758 g T a (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) ec96553_3747_1_1425 ec96553_3747_1_1835 (ec96553_3747_1_3568 g T a)

theorem ec96553_3747_1_3625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2009) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_2009 Bool.false (nat_lit 7) (ec96553_3747_1_3589 g T a)

theorem ec96553_3747_1_3639 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1784 → @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1240 ec96553_3747_1_1784) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2691 g T a (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1240 ec96553_3747_1_1784 (ec96553_3747_1_3593 g T a)

theorem ec96553_3747_1_3673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2062 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2025 ec96553_3747_1_2062) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2025 ec96553_3747_1_2062 Bool.false Bool.false (ec96553_3747_1_3625 g T a)

theorem ec96553_3747_1_3685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_469) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_469 ec96553_3747_1_84 (ec96553_3747_1_2218 g T a) (ec96553_3747_1_3642 g T a)

theorem ec96553_3747_1_3686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)) ec96553_3747_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_837 ec96553_3747_1_466) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2676 g T a ec96553_3747_1_466 ec96553_3747_1_84 (ec96553_3747_1_2219 g T a) (ec96553_3747_1_3645 g T a)

theorem ec96553_3747_1_3692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) ec96553_3747_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_469) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_469 ec96553_3747_1_84 (ec96553_3747_1_2218 g T a) (ec96553_3747_1_3642 g T a)

theorem ec96553_3747_1_3712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_593 g) (ec96553_3747_1_576 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1542 ec96553_3747_1_1511) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3153 g T a (ec96553_3747_1_3126 g T a)

theorem ec96553_3747_1_3713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1542 ec96553_3747_1_1511) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3712 g T a (ec96553_3747_1_563 g)

theorem ec96553_3747_1_3726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1441 ec96553_3747_1_1419) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3723 g T a (ec96553_3747_1_1957 g)

theorem ec96553_3747_1_3730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84)) (Nat.mul (nat_lit 10) ec96553_3747_1_1182) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2708 g T a ec96553_3747_1_84 ec96553_3747_1_1182 (nat_lit 10) (ec96553_3747_1_3685 g T a)

theorem ec96553_3747_1_3732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84) (Nat.mul (nat_lit 256) ec96553_3747_1_1185) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2695 g T a ec96553_3747_1_84 ec96553_3747_1_1185 (nat_lit 256) (ec96553_3747_1_3686 g T a)

theorem ec96553_3747_1_3734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84) (Nat.mul (nat_lit 256) ec96553_3747_1_1180) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2713 g T a ec96553_3747_1_84 ec96553_3747_1_1180 (nat_lit 256) (ec96553_3747_1_3692 g T a)

theorem ec96553_3747_1_3738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_435) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_435 ec96553_3747_1_93 (ec96553_3747_1_2182 g T a) (ec96553_3747_1_3691 g T a)

theorem ec96553_3747_1_3745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_435) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_435 ec96553_3747_1_93 (ec96553_3747_1_2182 g T a) (ec96553_3747_1_3691 g T a)

theorem ec96553_3747_1_3761 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2070) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2070 Bool.false (nat_lit 524287) (ec96553_3747_1_3713 g T a)

theorem ec96553_3747_1_3770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_462 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_582) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_582 (ec96553_3747_1_462 g) (ec96553_3747_1_2435 g T a) (ec96553_3747_1_3703 g T a)

theorem ec96553_3747_1_3774 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_93 ec96553_3747_1_1144 → @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1208 ec96553_3747_1_1144) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2690 g T a ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_1208 ec96553_3747_1_1144 (ec96553_3747_1_3729 g T a)

theorem ec96553_3747_1_3775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_93 ec96553_3747_1_1147 → @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1213 ec96553_3747_1_1147) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_1213 ec96553_3747_1_1147 (ec96553_3747_1_3730 g T a)

theorem ec96553_3747_1_3782 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1964) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1964 Bool.false (nat_lit 524287) (ec96553_3747_1_3726 g T a)

theorem ec96553_3747_1_3790 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) ec96553_3747_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_407) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_407 ec96553_3747_1_98 (ec96553_3747_1_2151 g T a) (ec96553_3747_1_3744 g T a)

theorem ec96553_3747_1_3794 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_407) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_407 ec96553_3747_1_98 (ec96553_3747_1_2151 g T a) (ec96553_3747_1_3744 g T a)

theorem ec96553_3747_1_3818 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2005 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1979 ec96553_3747_1_2005) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_1979 ec96553_3747_1_2005 Bool.false Bool.false (ec96553_3747_1_3782 g T a)

theorem ec96553_3747_1_3824 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_638 ec96553_3747_1_1101 → @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1127 ec96553_3747_1_1101) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a ec96553_3747_1_98 ec96553_3747_1_638 ec96553_3747_1_1127 ec96553_3747_1_1101 (ec96553_3747_1_3794 g T a)

theorem ec96553_3747_1_3834 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_394) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_394 ec96553_3747_1_638 (ec96553_3747_1_1977 g T a) (ec96553_3747_1_3788 g T a)

theorem ec96553_3747_1_3838 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_394) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_394 ec96553_3747_1_638 (ec96553_3747_1_1977 g T a) (ec96553_3747_1_3788 g T a)

theorem ec96553_3747_1_3858 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_781 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_364) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_364 (ec96553_3747_1_781 g T) (ec96553_3747_1_1644 g T a) (ec96553_3747_1_3831 g T a)

theorem ec96553_3747_1_3866 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_83 g) ec96553_3747_1_1280 → @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1088 ec96553_3747_1_1280) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2698 g T a ec96553_3747_1_638 (ec96553_3747_1_83 g) ec96553_3747_1_1088 ec96553_3747_1_1280 (ec96553_3747_1_3834 g T a)

theorem ec96553_3747_1_3879 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_83 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_537) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_537 (ec96553_3747_1_83 g) (ec96553_3747_1_2396 g T a) (ec96553_3747_1_3820 g T a)

theorem ec96553_3747_1_3880 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_83 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_537) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_537 (ec96553_3747_1_83 g) (ec96553_3747_1_2396 g T a) (ec96553_3747_1_3820 g T a)

theorem ec96553_3747_1_3884 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_713 g) (ec96553_3747_1_593 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1520 ec96553_3747_1_1488) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3191 g T a (ec96553_3747_1_3282 g T a)

theorem ec96553_3747_1_3885 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1520 ec96553_3747_1_1488) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3884 g T a (ec96553_3747_1_1957 g)

theorem ec96553_3747_1_3892 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (ec96553_3747_1_159 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_843 ec96553_3747_1_289) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2682 g T a ec96553_3747_1_289 (ec96553_3747_1_159 g T) (ec96553_3747_1_1569 g T a) (ec96553_3747_1_3857 g T a)

theorem ec96553_3747_1_3915 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_3747_1_83 g))) (Nat.mul (nat_lit 100) ec96553_3747_1_1306) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2760 g T a (ec96553_3747_1_83 g) ec96553_3747_1_1306 (nat_lit 100) (ec96553_3747_1_3879 g T a)

theorem ec96553_3747_1_3919 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_85 ec96553_3747_1_1560 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1318 ec96553_3747_1_1560) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2762 g T a (ec96553_3747_1_83 g) ec96553_3747_1_85 ec96553_3747_1_1318 ec96553_3747_1_1560 (ec96553_3747_1_3880 g T a)

theorem ec96553_3747_1_3924 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_154 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_513) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_513 (ec96553_3747_1_154 T) (ec96553_3747_1_2383 g T a) (ec96553_3747_1_3878 g T a)

theorem ec96553_3747_1_3926 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2043) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2043 Bool.false (nat_lit 524287) (ec96553_3747_1_3885 g T a)

theorem ec96553_3747_1_3946 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1764 ec96553_3747_1_735) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_3909 g T a (ec96553_3747_1_2726 g T hT)

theorem ec96553_3747_1_3958 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_462 g) ec96553_3747_1_1356 → @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1328 ec96553_3747_1_1356) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a (ec96553_3747_1_163 g) (ec96553_3747_1_462 g) ec96553_3747_1_1328 ec96553_3747_1_1356 (ec96553_3747_1_3915 g T a)

theorem ec96553_3747_1_3973 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468)) (Nat.mul (nat_lit 594) ec96553_3747_1_992) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2712 g T a ec96553_3747_1_468 ec96553_3747_1_992 (nat_lit 594) (ec96553_3747_1_3932 g T a)

theorem ec96553_3747_1_3975 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_85 ec96553_3747_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1552 ec96553_3747_1_1461) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3033 g T a (ec96553_3747_1_3553 g T a)

theorem ec96553_3747_1_3976 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1552 ec96553_3747_1_1461) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3975 g T a ec96553_3747_1_210

theorem ec96553_3747_1_3983 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_2000) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_2000 Bool.false (nat_lit 131071) (ec96553_3747_1_3946 g T hT a)

theorem ec96553_3747_1_3985 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_3747_1_1191 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_495) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_495 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2330 g T a) (ec96553_3747_1_3923 g T a)

theorem ec96553_3747_1_3995 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1537 ec96553_3747_1_1074) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2691 g T a (ec96553_3747_1_979 g T) (ec96553_3747_1_781 g T) ec96553_3747_1_1537 ec96553_3747_1_1074 (ec96553_3747_1_2675 g T a ec96553_3747_1_810 (ec96553_3747_1_979 g T) (ec96553_3747_1_2644 g T a) (ec96553_3747_1_2673 g T a)) (ec96553_3747_1_3858 g T a)

theorem ec96553_3747_1_4000 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_1890 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2012 ec96553_3747_1_1890) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_2012 ec96553_3747_1_1890 Bool.false Bool.true (ec96553_3747_1_3983 g T hT a)

theorem ec96553_3747_1_4016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2669 g T a) ec96553_3747_1_148 ec96553_3747_1_1200 → @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1038 ec96553_3747_1_1200) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2701 g T a ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_1038 ec96553_3747_1_1200 (ec96553_3747_1_3973 g T a)

theorem ec96553_3747_1_4024 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1536 ec96553_3747_1_1080) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3997 g T a (ec96553_3747_1_2393 g T)

theorem ec96553_3747_1_4026 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1537 ec96553_3747_1_1074) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3995 g T a (ec96553_3747_1_2393 g T)

theorem ec96553_3747_1_4029 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2049) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2049 Bool.false (nat_lit 524287) (ec96553_3747_1_3976 g T a)

theorem ec96553_3747_1_4030 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1840 → @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1272 ec96553_3747_1_1840) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2758 g T a (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) ec96553_3747_1_1272 ec96553_3747_1_1840 (ec96553_3747_1_3985 g T a)

theorem ec96553_3747_1_4033 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_1331 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_466) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_466 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2247 g T a) (ec96553_3747_1_3984 g T a)

theorem ec96553_3747_1_4067 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1919) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1919 Bool.false (nat_lit 524287) (ec96553_3747_1_4024 g T a)

theorem ec96553_3747_1_4068 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_1914) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1914 Bool.false (nat_lit 2097151) (ec96553_3747_1_4026 g T a)

theorem ec96553_3747_1_4070 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1538 ec96553_3747_1_1312) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_3947 g T a (ec96553_3747_1_2819 g T hT)

theorem ec96553_3747_1_4072 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_1990 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2060 ec96553_3747_1_1990) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2060 ec96553_3747_1_1990 Bool.false Bool.false (ec96553_3747_1_4029 g T a)

theorem ec96553_3747_1_4076 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_1331 g T)) (Nat.mul (nat_lit 2) ec96553_3747_1_1227) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2767 g T a (ec96553_3747_1_1331 g T) ec96553_3747_1_1227 (nat_lit 2) (ec96553_3747_1_4033 g T a)

theorem ec96553_3747_1_4078 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_439) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_439 ec96553_3747_1_84 (ec96553_3747_1_2206 g T a) (ec96553_3747_1_4032 g T a)

theorem ec96553_3747_1_4080 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_439) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_439 ec96553_3747_1_84 (ec96553_3747_1_2206 g T a) (ec96553_3747_1_4032 g T a)

theorem ec96553_3747_1_4103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.mul (Nat.succ (nat_lit 131071)) ec96553_3747_1_1967) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2543 g T a ec96553_3747_1_1967 Bool.false (nat_lit 131071) (ec96553_3747_1_4070 g T hT a)

theorem ec96553_3747_1_4114 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2301 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1932 ec96553_3747_1_2301) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_1932 ec96553_3747_1_2301 Bool.false Bool.false (ec96553_3747_1_4068 g T a)

theorem ec96553_3747_1_4115 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1931 ec96553_3747_1_2299) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_1931 ec96553_3747_1_2299 Bool.false Bool.false (ec96553_3747_1_4067 g T a)

theorem ec96553_3747_1_4118 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1493 ec96553_3747_1_1222) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4035 g T a (ec96553_3747_1_2808 g T)

theorem ec96553_3747_1_4131 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2281 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1995 ec96553_3747_1_2281) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_1995 ec96553_3747_1_2281 Bool.false Bool.true (ec96553_3747_1_4103 g T hT a)

theorem ec96553_3747_1_4137 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec96553_3747_1_84)) (Nat.mul (nat_lit 10) ec96553_3747_1_1192) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2760 g T a ec96553_3747_1_84 ec96553_3747_1_1192 (nat_lit 10) (ec96553_3747_1_4078 g T a)

theorem ec96553_3747_1_4138 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec96553_3747_1_84) (Nat.mul (nat_lit 256) ec96553_3747_1_1204) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2767 g T a ec96553_3747_1_84 ec96553_3747_1_1204 (nat_lit 256) (ec96553_3747_1_4080 g T a)

theorem ec96553_3747_1_4140 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_409) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_409 ec96553_3747_1_93 (ec96553_3747_1_2176 g T a) (ec96553_3747_1_4079 g T a)

theorem ec96553_3747_1_4141 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_409) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_409 ec96553_3747_1_93 (ec96553_3747_1_2176 g T a) (ec96553_3747_1_4079 g T a)

theorem ec96553_3747_1_4158 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 3)) ec96553_3747_1_1936) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1936 Bool.false (nat_lit 3) (ec96553_3747_1_4118 g T a)

theorem ec96553_3747_1_4172 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_93 ec96553_3747_1_1164 → @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1247 ec96553_3747_1_1164) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a ec96553_3747_1_142 ec96553_3747_1_93 ec96553_3747_1_1247 ec96553_3747_1_1164 (ec96553_3747_1_4137 g T a)

theorem ec96553_3747_1_4177 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_390) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_390 ec96553_3747_1_98 (ec96553_3747_1_2143 g T a) (ec96553_3747_1_4142 g T a)

theorem ec96553_3747_1_4179 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_390) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_390 ec96553_3747_1_98 (ec96553_3747_1_2143 g T a) (ec96553_3747_1_4142 g T a)

theorem ec96553_3747_1_4195 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_87 ec96553_3747_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1445 ec96553_3747_1_1507) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3602 g T a (ec96553_3747_1_3202 g T a)

theorem ec96553_3747_1_4196 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1445 ec96553_3747_1_1507) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4195 g T a ec96553_3747_1_54

theorem ec96553_3747_1_4209 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_638 ec96553_3747_1_1102 → @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1143 ec96553_3747_1_1102) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a ec96553_3747_1_98 ec96553_3747_1_638 ec96553_3747_1_1143 ec96553_3747_1_1102 (ec96553_3747_1_4177 g T a)

theorem ec96553_3747_1_4226 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2017) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2017 Bool.false (nat_lit 524287) (ec96553_3747_1_4196 g T a)

theorem ec96553_3747_1_4234 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2025 ec96553_3747_1_2062) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3673 g T a (ec96553_3747_1_3195 g T a)

theorem ec96553_3747_1_4244 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_306) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_306 ec96553_3747_1_638 (ec96553_3747_1_1496 g T a) (ec96553_3747_1_4214 g T a)

theorem ec96553_3747_1_4246 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) ec96553_3747_1_638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_306) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_306 ec96553_3747_1_638 (ec96553_3747_1_1496 g T a) (ec96553_3747_1_4214 g T a)

theorem ec96553_3747_1_4252 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_83 g) ec96553_3747_1_85) (Nat.add ec96553_3747_1_1318 ec96553_3747_1_1560) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3919 g T a (ec96553_3747_1_2989 g T a)

theorem ec96553_3747_1_4254 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1338 ec96553_3747_1_1308) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4235 g T a (ec96553_3747_1_2657 g)

theorem ec96553_3747_1_4260 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2076 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2034 ec96553_3747_1_2076) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2034 ec96553_3747_1_2076 Bool.false Bool.false (ec96553_3747_1_4226 g T a)

theorem ec96553_3747_1_4271 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (ec96553_3747_1_159 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec96553_3747_1_894 ec96553_3747_1_248) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2753 g T a ec96553_3747_1_248 (ec96553_3747_1_159 g T) (ec96553_3747_1_1334 g T a) (ec96553_3747_1_4245 g T a)

theorem ec96553_3747_1_4274 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_83 g) ec96553_3747_1_1318 → @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1095 ec96553_3747_1_1318) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2766 g T a ec96553_3747_1_638 (ec96553_3747_1_83 g) ec96553_3747_1_1095 ec96553_3747_1_1318 (ec96553_3747_1_4244 g T a)

theorem ec96553_3747_1_4280 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1895) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1895 Bool.false (nat_lit 524287) (ec96553_3747_1_4254 g T a)

theorem ec96553_3747_1_4299 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1738 ec96553_3747_1_1633) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3317 g T a (ec96553_3747_1_3660 g T a)

theorem ec96553_3747_1_4341 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1363 g T) (ec96553_3747_1_947 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1577 ec96553_3747_1_1252) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2965 g T a (ec96553_3747_1_4076 g T a)

theorem ec96553_3747_1_4346 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1459 ec96553_3747_1_1942) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4316 g T a (ec96553_3747_1_2664 g)

theorem ec96553_3747_1_4373 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2201) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_2201 Bool.false (nat_lit 524287) (ec96553_3747_1_4346 g T a)

theorem ec96553_3747_1_4376 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1389 ec96553_3747_1_1155) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3371 g T a (ec96553_3747_1_3738 g T a)

theorem ec96553_3747_1_4380 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1577 ec96553_3747_1_1252) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4341 g T a (ec96553_3747_1_2808 g T)

theorem ec96553_3747_1_4394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1694 ec96553_3747_1_1619) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_3474 g T a (ec96553_3747_1_3664 g T hT a)

theorem ec96553_3747_1_4401 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_98 ec96553_3747_1_1130 → @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1869 ec96553_3747_1_1130) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_1869 ec96553_3747_1_1130 (ec96553_3747_1_4376 g T a)

theorem ec96553_3747_1_4407 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2316 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2208 ec96553_3747_1_2316) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2208 ec96553_3747_1_2316 Bool.false Bool.true (ec96553_3747_1_4373 g T a)

theorem ec96553_3747_1_4410 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 3)) ec96553_3747_1_1971) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1971 Bool.false (nat_lit 3) (ec96553_3747_1_4380 g T a)

theorem ec96553_3747_1_4438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1962 ec96553_3747_1_1845) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4201 g T a (ec96553_3747_1_3027 g T a)

theorem ec96553_3747_1_4456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1351 ec96553_3747_1_1037) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3382 g T a (ec96553_3747_1_3892 g T a)

theorem ec96553_3747_1_4506 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1107 ec96553_3747_1_1287) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4491 g T a (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_4510 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_559 g) (ec96553_3747_1_246 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1540 ec96553_3747_1_1983) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3105 g T a (ec96553_3747_1_4252 g T a)

theorem ec96553_3747_1_4516 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_1776) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1776 Bool.false (nat_lit 51904511) (ec96553_3747_1_4506 g T a)

theorem ec96553_3747_1_4521 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1540 ec96553_3747_1_1983) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4510 g T a (ec96553_3747_1_2664 g)

theorem ec96553_3747_1_4532 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_1718 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1803 ec96553_3747_1_1718) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_1803 ec96553_3747_1_1718 Bool.false Bool.false (ec96553_3747_1_4516 g T a)

theorem ec96553_3747_1_4540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1979 ec96553_3747_1_2005) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3818 g T a (ec96553_3747_1_3678 g T a)

theorem ec96553_3747_1_4542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1208 ec96553_3747_1_1144) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3774 g T a (ec96553_3747_1_3739 g T a)

theorem ec96553_3747_1_4543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1213 ec96553_3747_1_1147) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3775 g T a (ec96553_3747_1_3745 g T a)

theorem ec96553_3747_1_4544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1213 ec96553_3747_1_1147) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4543 g T a ec96553_3747_1_221

theorem ec96553_3747_1_4545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1208 ec96553_3747_1_1144) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4542 g T a ec96553_3747_1_221

theorem ec96553_3747_1_4550 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2238) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2238 Bool.false (nat_lit 524287) (ec96553_3747_1_4521 g T a)

theorem ec96553_3747_1_4557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_1769) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1769 Bool.false (nat_lit 51904511) (ec96553_3747_1_4545 g T a)

theorem ec96553_3747_1_4558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 207618047)) ec96553_3747_1_1773) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1773 Bool.false (nat_lit 207618047) (ec96553_3747_1_4544 g T a)

theorem ec96553_3747_1_4566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1766 ec96553_3747_1_1529) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4525 g T a (ec96553_3747_1_2819 g T hT)

theorem ec96553_3747_1_4569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_1734 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1783 ec96553_3747_1_1734) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_1783 ec96553_3747_1_1734 Bool.false Bool.false (ec96553_3747_1_4558 g T a)

theorem ec96553_3747_1_4571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_1739 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1781 ec96553_3747_1_1739) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_1781 ec96553_3747_1_1739 Bool.false Bool.false (ec96553_3747_1_4557 g T a)

theorem ec96553_3747_1_4585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2168) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_2168 Bool.false (nat_lit 524287) (ec96553_3747_1_4566 g T hT a)

theorem ec96553_3747_1_4590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1127 ec96553_3747_1_1101) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3824 g T a (ec96553_3747_1_3838 g T a)

theorem ec96553_3747_1_4592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1127 ec96553_3747_1_1101) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4590 g T a ec96553_3747_1_1050

theorem ec96553_3747_1_4605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2093 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2174 ec96553_3747_1_2093) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2174 ec96553_3747_1_2093 Bool.false Bool.false (ec96553_3747_1_4585 g T hT a)

theorem ec96553_3747_1_4609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 207618047)) ec96553_3747_1_1695) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1695 Bool.false (nat_lit 207618047) (ec96553_3747_1_4592 g T a)

theorem ec96553_3747_1_4615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1721 ec96553_3747_1_2134) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_1721 ec96553_3747_1_2134 Bool.false Bool.false (ec96553_3747_1_4609 g T a)

theorem ec96553_3747_1_4616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1328 ec96553_3747_1_1356) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3958 g T a (ec96553_3747_1_3770 g T a)

theorem ec96553_3747_1_4617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1328 ec96553_3747_1_1356) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4616 g T a (ec96553_3747_1_368 g)

theorem ec96553_3747_1_4619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec96553_3747_1_162 ec96553_3747_1_93)) (Nat.add ec96553_3747_1_1456 ec96553_3747_1_1176) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3601 g T a (ec96553_3747_1_4140 g T a)

theorem ec96553_3747_1_4621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1038 ec96553_3747_1_1200) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4016 g T a (ec96553_3747_1_3732 g T a)

theorem ec96553_3747_1_4625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1038 ec96553_3747_1_1200) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4621 g T a ec96553_3747_1_344

theorem ec96553_3747_1_4628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1913) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1913 Bool.false (nat_lit 524287) (ec96553_3747_1_4617 g T a)

theorem ec96553_3747_1_4633 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 2027519)) ec96553_3747_1_1710) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_1710 Bool.false (nat_lit 2027519) (ec96553_3747_1_4625 g T a)

theorem ec96553_3747_1_4634 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1700 ec96553_3747_1_2193) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3419 g T a (ec96553_3747_1_4299 g T a)

theorem ec96553_3747_1_4635 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_98 ec96553_3747_1_1151 → @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1904 ec96553_3747_1_1151) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a ec96553_3747_1_299 ec96553_3747_1_98 ec96553_3747_1_1904 ec96553_3747_1_1151 (ec96553_3747_1_4619 g T a)

theorem ec96553_3747_1_4658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_997 g T a) (ec96553_3747_1_159 g T)) (Nat.add ec96553_3747_1_1416 ec96553_3747_1_1081) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3612 g T a (ec96553_3747_1_4271 g T a)

theorem ec96553_3747_1_4662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1672 ec96553_3747_1_2195) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3567 g T a (ec96553_3747_1_4318 g T a)

theorem ec96553_3747_1_4666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1991 ec96553_3747_1_1946) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3852 g T a (ec96553_3747_1_4158 g T a)

theorem ec96553_3747_1_4672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2328 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2323 ec96553_3747_1_2328) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_2323 ec96553_3747_1_2328 Bool.false Bool.false (ec96553_3747_1_4662 g T a)

theorem ec96553_3747_1_4681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2326 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2295 ec96553_3747_1_2326) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2295 ec96553_3747_1_2326 Bool.false Bool.false (ec96553_3747_1_4666 g T a)

theorem ec96553_3747_1_4683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2034 ec96553_3747_1_2076) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4260 g T a (ec96553_3747_1_3761 g T a)

theorem ec96553_3747_1_4707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2102 ec96553_3747_1_2272) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3559 g T a (ec96553_3747_1_4438 g T a)

theorem ec96553_3747_1_4709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1095 ec96553_3747_1_1318) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4274 g T a (ec96553_3747_1_3880 g T a)

theorem ec96553_3747_1_4716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1095 ec96553_3747_1_1318) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4709 g T a (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_4718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2415 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2421 ec96553_3747_1_2415) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_2421 ec96553_3747_1_2415 Bool.true Bool.true (ec96553_3747_1_4707 g T a)

theorem ec96553_3747_1_4725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_1649 ec96553_3747_1_2179) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_3763 g T a (ec96553_3747_1_4394 g T hT a)

theorem ec96553_3747_1_4728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_1791) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1791 Bool.false (nat_lit 51904511) (ec96553_3747_1_4716 g T a)

theorem ec96553_3747_1_4731 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1869 ec96553_3747_1_1130) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4401 g T a (ec96553_3747_1_3790 g T a)

theorem ec96553_3747_1_4734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1869 ec96553_3747_1_1130) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4731 g T a ec96553_3747_1_338

theorem ec96553_3747_1_4738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1240 ec96553_3747_1_1784) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3639 g T a (ec96553_3747_1_4456 g T a)

theorem ec96553_3747_1_4741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1240 ec96553_3747_1_1784) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4738 g T a (ec96553_3747_1_1119 g T a)

theorem ec96553_3747_1_4743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_93 ec96553_3747_1_142 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1247 ec96553_3747_1_1164) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4172 g T a (ec96553_3747_1_4141 g T a)

theorem ec96553_3747_1_4744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1247 ec96553_3747_1_1164) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4743 g T a ec96553_3747_1_221

theorem ec96553_3747_1_4750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 207618047)) ec96553_3747_1_2126) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_2126 Bool.false (nat_lit 207618047) (ec96553_3747_1_4734 g T a)

theorem ec96553_3747_1_4755 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2112) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_2112 Bool.false (nat_lit 7) (ec96553_3747_1_4741 g T a)

theorem ec96553_3747_1_4759 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_1795) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1795 Bool.false (nat_lit 51904511) (ec96553_3747_1_4744 g T a)

theorem ec96553_3747_1_4764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2140 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2118 ec96553_3747_1_2140) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2118 ec96553_3747_1_2140 Bool.false Bool.false (ec96553_3747_1_4755 g T a)

theorem ec96553_3747_1_4790 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_638 ec96553_3747_1_98 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1143 ec96553_3747_1_1102) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4209 g T a (ec96553_3747_1_4246 g T a)

theorem ec96553_3747_1_4791 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1143 ec96553_3747_1_1102) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4790 g T a ec96553_3747_1_1050

theorem ec96553_3747_1_4803 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_1712) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1712 Bool.false (nat_lit 51904511) (ec96553_3747_1_4791 g T a)

theorem ec96553_3747_1_4806 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1866 ec96553_3747_1_872) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4799 g T a (ec96553_3747_1_2726 g T hT)

theorem ec96553_3747_1_4813 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2318 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1740 ec96553_3747_1_2318) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_1740 ec96553_3747_1_2318 Bool.false Bool.false (ec96553_3747_1_4803 g T a)

theorem ec96553_3747_1_4815 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2060 ec96553_3747_1_1990) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4072 g T a (ec96553_3747_1_4410 g T a)

theorem ec96553_3747_1_4818 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_2089) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2715 g T a ec96553_3747_1_2089 Bool.false (nat_lit 524287) (ec96553_3747_1_4806 g T hT a)

theorem ec96553_3747_1_4820 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2347 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2313 ec96553_3747_1_2347) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2313 ec96553_3747_1_2347 Bool.false Bool.false (ec96553_3747_1_4815 g T a)

theorem ec96553_3747_1_4883 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_98 ec96553_3747_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1904 ec96553_3747_1_1151) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4635 g T a (ec96553_3747_1_4179 g T a)

theorem ec96553_3747_1_4884 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1904 ec96553_3747_1_1151) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4883 g T a ec96553_3747_1_338

theorem ec96553_3747_1_4885 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1118 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1272 ec96553_3747_1_1840) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4030 g T a (ec96553_3747_1_4658 g T a)

theorem ec96553_3747_1_4886 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1272 ec96553_3747_1_1840) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4885 g T a (ec96553_3747_1_1119 g T a)

theorem ec96553_3747_1_4892 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 51904511)) ec96553_3747_1_2155) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2155 Bool.false (nat_lit 51904511) (ec96553_3747_1_4884 g T a)

theorem ec96553_3747_1_4894 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2144) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2144 Bool.false (nat_lit 7) (ec96553_3747_1_4886 g T a)

theorem ec96553_3747_1_4897 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_1819 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2159 ec96553_3747_1_1819) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2159 ec96553_3747_1_1819 Bool.false Bool.false (ec96553_3747_1_4892 g T a)

theorem ec96553_3747_1_4899 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2165 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2152 ec96553_3747_1_2165) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2152 ec96553_3747_1_2165 Bool.false Bool.false (ec96553_3747_1_4894 g T a)

theorem ec96553_3747_1_4911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1813 ec96553_3747_1_2303) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4492 g T a (ec96553_3747_1_4540 g T a)

theorem ec96553_3747_1_4917 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2485 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2398 ec96553_3747_1_2485) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2398 ec96553_3747_1_2485 Bool.false Bool.false (ec96553_3747_1_4911 g T a)

theorem ec96553_3747_1_4918 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2295 ec96553_3747_1_2326) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4681 g T a (ec96553_3747_1_4234 g T a)

theorem ec96553_3747_1_4925 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1803 ec96553_3747_1_1718) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4532 g T a (ec96553_3747_1_4598 g T hT a)

theorem ec96553_3747_1_4943 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1781 ec96553_3747_1_1739) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4571 g T a (ec96553_3747_1_4633 g T a)

theorem ec96553_3747_1_4949 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2237 ec96553_3747_1_2229) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2237 ec96553_3747_1_2229 Bool.false Bool.false (ec96553_3747_1_4943 g T a)

theorem ec96553_3747_1_4952 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2105 ec96553_3747_1_1905) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4795 g T a (ec96553_3747_1_4280 g T a)

theorem ec96553_3747_1_4966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2323 ec96553_3747_1_2328) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4672 g T a (ec96553_3747_1_4634 g T a)

theorem ec96553_3747_1_4972 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1721 ec96553_3747_1_2134) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4615 g T a (ec96553_3747_1_4750 g T a)

theorem ec96553_3747_1_4977 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2260 ec96553_3747_1_2306) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4645 g T a (ec96553_3747_1_4725 g T hT a)

theorem ec96553_3747_1_4979 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2588 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2459 ec96553_3747_1_2588) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_2459 ec96553_3747_1_2588 Bool.false Bool.true (ec96553_3747_1_4977 g T hT a)

theorem ec96553_3747_1_4983 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2174 ec96553_3747_1_2093) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4605 g T hT a (ec96553_3747_1_4818 g T hT a)

theorem ec96553_3747_1_4986 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2285 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2370 ec96553_3747_1_2285) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2370 ec96553_3747_1_2285 Bool.false Bool.true (ec96553_3747_1_4983 g T hT a)

theorem ec96553_3747_1_5010 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2208 ec96553_3747_1_2316) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4407 g T a (ec96553_3747_1_4952 g T a)

theorem ec96553_3747_1_5015 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2502 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2457 ec96553_3747_1_2502) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2457 ec96553_3747_1_2502 Bool.true Bool.true (ec96553_3747_1_5010 g T a)

theorem ec96553_3747_1_5017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_1931 ec96553_3747_1_2299) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4115 g T a (ec96553_3747_1_4973 g T a)

theorem ec96553_3747_1_5018 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1932 ec96553_3747_1_2301) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4114 g T a (ec96553_3747_1_4972 g T a)

theorem ec96553_3747_1_5021 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2432 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2412 ec96553_3747_1_2432) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2412 ec96553_3747_1_2432 Bool.false Bool.false (ec96553_3747_1_5017 g T a)

theorem ec96553_3747_1_5022 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2431 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2414 ec96553_3747_1_2431) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2414 ec96553_3747_1_2431 Bool.false Bool.false (ec96553_3747_1_5018 g T a)

theorem ec96553_3747_1_5027 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2159 ec96553_3747_1_1819) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4897 g T a (ec96553_3747_1_4759 g T a)

theorem ec96553_3747_1_5043 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2398 ec96553_3747_1_2485) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4917 g T a (ec96553_3747_1_4918 g T a)

theorem ec96553_3747_1_5048 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2237 ec96553_3747_1_2229) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4949 g T a (ec96553_3747_1_4925 g T hT a)

theorem ec96553_3747_1_5053 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2366 ec96553_3747_1_2495) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4940 g T a (ec96553_3747_1_4966 g T a)

theorem ec96553_3747_1_5054 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) ec96553_3747_1_2736 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2536 g T a) (Nat.add ec96553_3747_1_2611 ec96553_3747_1_2736) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2546 g T a ec96553_3747_1_2611 ec96553_3747_1_2736 Bool.true Bool.true (ec96553_3747_1_5053 g T a)

theorem ec96553_3747_1_5055 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1740 ec96553_3747_1_2318) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4813 g T a (ec96553_3747_1_5027 g T a)

theorem ec96553_3747_1_5059 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2470 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2406 ec96553_3747_1_2470) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2406 ec96553_3747_1_2470 Bool.false Bool.false (ec96553_3747_1_5055 g T a)

theorem ec96553_3747_1_5078 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2412 ec96553_3747_1_2432) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_5021 g T a (ec96553_3747_1_5048 g T hT a)

theorem ec96553_3747_1_5079 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) ec96553_3747_1_2656 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add ec96553_3747_1_2591 ec96553_3747_1_2656) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2693 g T a ec96553_3747_1_2591 ec96553_3747_1_2656 Bool.false Bool.true (ec96553_3747_1_5078 g T hT a)

theorem ec96553_3747_1_5111 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2715 g T a

theorem ec96553_3747_1_5113 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a

theorem ec96553_3747_1_5122 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2693 g T a

theorem ec96553_3747_1_5124 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a

theorem ec96553_3747_1_5125 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a

theorem ec96553_3747_1_5132 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5113 g T a

theorem ec96553_3747_1_5133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5125 g T a

theorem ec96553_3747_1_5136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5111 g T a

theorem ec96553_3747_1_5141 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5124 g T a

theorem ec96553_3747_1_5142 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2669 g T a) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5122 g T a

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec4053_686_1_32 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec4053_686_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_46

@[reducible] noncomputable def ec4053_686_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_46

@[reducible] noncomputable def ec4053_686_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_62

@[reducible] noncomputable def ec4053_686_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_62

@[reducible] noncomputable def ec4053_686_1_90 :
    Nat :=
  ec4053_686_1_70 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_98 :
    Nat :=
  ec4053_686_1_82 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_100 :
    Nat :=
  ec4053_686_1_79 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_107 :
    Nat :=
  ec4053_686_1_76 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_97

@[reducible] noncomputable def ec4053_686_1_113 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_106

@[reducible] noncomputable def ec4053_686_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_96

@[reducible] noncomputable def ec4053_686_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_97

@[reducible] noncomputable def ec4053_686_1_117 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_96

theorem ec4053_686_1_119 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_80 T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec4053_686_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_89

@[reducible] noncomputable def ec4053_686_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_92

@[reducible] noncomputable def ec4053_686_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_89

@[reducible] noncomputable def ec4053_686_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_92

@[reducible] noncomputable def ec4053_686_1_132 :
    Nat :=
  ec4053_686_1_113 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_134 :
    Nat :=
  ec4053_686_1_114 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_135 :
    Nat :=
  ec4053_686_1_109 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_139 :
    Nat :=
  ec4053_686_1_70 ec4053_686_1_4

@[reducible] noncomputable def ec4053_686_1_141 :
    Nat :=
  Nat.mul (nat_lit 3303424) ec4053_686_1_107

@[reducible] noncomputable def ec4053_686_1_144 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_686_1_100

@[reducible] noncomputable def ec4053_686_1_146 :
    Nat :=
  ec4053_686_1_123 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_148 :
    Nat :=
  ec4053_686_1_79 ec4053_686_1_3

@[reducible] noncomputable def ec4053_686_1_149 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec4053_686_1_98

@[reducible] noncomputable def ec4053_686_1_152 :
    Nat :=
  ec4053_686_1_117 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_153 :
    Nat :=
  ec4053_686_1_116 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_154 :
    Nat :=
  ec4053_686_1_126 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_155 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_686_1_90

@[reducible] noncomputable def ec4053_686_1_157 :
    Nat :=
  ec4053_686_1_122 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_158 :
    Nat :=
  ec4053_686_1_120 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_137

@[reducible] noncomputable def ec4053_686_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_137

@[reducible] noncomputable def ec4053_686_1_169 :
    Nat :=
  ec4053_686_1_122 ec4053_686_1_9

@[reducible] noncomputable def ec4053_686_1_174 :
    Nat :=
  Nat.mul (nat_lit 2125) ec4053_686_1_152

@[reducible] noncomputable def ec4053_686_1_176 :
    Nat :=
  ec4053_686_1_109 ec4053_686_1_6

@[reducible] noncomputable def ec4053_686_1_179 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4053_686_1_134

@[reducible] noncomputable def ec4053_686_1_181 :
    Nat :=
  ec4053_686_1_164 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_183 :
    Nat :=
  ec4053_686_1_165 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_188 :
    Nat :=
  Nat.mul (nat_lit 2125) ec4053_686_1_132

@[reducible] noncomputable def ec4053_686_1_190 :
    Nat :=
  ec4053_686_1_123 ec4053_686_1_18

@[reducible] noncomputable def ec4053_686_1_192 :
    Nat :=
  Nat.mul (nat_lit 2125) ec4053_686_1_154

@[reducible] noncomputable def ec4053_686_1_197 :
    Nat :=
  ec4053_686_1_120 ec4053_686_1_18

@[reducible] noncomputable def ec4053_686_1_207 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_686_1_158

@[reducible] noncomputable def ec4053_686_1_208 :
    Nat :=
  ec4053_686_1_116 ec4053_686_1_6

@[reducible] noncomputable def ec4053_686_1_210 :
    Nat :=
  ec4053_686_1_114 ec4053_686_1_1

@[reducible] noncomputable def ec4053_686_1_212 :
    Nat :=
  ec4053_686_1_126 ec4053_686_1_9

@[reducible] noncomputable def ec4053_686_1_215 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec4053_686_1_144

@[reducible] noncomputable def ec4053_686_1_218 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3303422)) ec4053_686_1_155

theorem ec4053_686_1_219 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec4053_686_1_55)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec4053_686_1_55)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec4053_686_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec4053_686_1_55) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec4053_686_1_32 g ec4053_686_1_55 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec4053_686_1_220 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec4053_686_1_59)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec4053_686_1_59)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec4053_686_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec4053_686_1_59) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec4053_686_1_59 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec4053_686_1_221 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec4053_686_1_64)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec4053_686_1_64)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec4053_686_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec4053_686_1_64) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec4053_686_1_32 g ec4053_686_1_64 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec4053_686_1_224 :
    Nat :=
  ec4053_686_1_164 ec4053_686_1_0

@[reducible] noncomputable def ec4053_686_1_228 :
    Nat :=
  ec4053_686_1_114 ec4053_686_1_47

@[reducible] noncomputable def ec4053_686_1_230 :
    Nat :=
  ec4053_686_1_117 ec4053_686_1_47

@[reducible] noncomputable def ec4053_686_1_232 :
    Nat :=
  Nat.mul (nat_lit 64) ec4053_686_1_169

@[reducible] noncomputable def ec4053_686_1_233 :
    Nat :=
  ec4053_686_1_109 ec4053_686_1_52

@[reducible] noncomputable def ec4053_686_1_235 :
    Nat :=
  Nat.mul (nat_lit 2125) ec4053_686_1_183

@[reducible] noncomputable def ec4053_686_1_236 :
    Nat :=
  ec4053_686_1_165 ec4053_686_1_0

@[reducible] noncomputable def ec4053_686_1_237 :
    Nat :=
  ec4053_686_1_120 ec4053_686_1_54

@[reducible] noncomputable def ec4053_686_1_238 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_686_1_197

@[reducible] noncomputable def ec4053_686_1_244 :
    Nat :=
  ec4053_686_1_126 ec4053_686_1_66

@[reducible] noncomputable def ec4053_686_1_245 :
    Nat :=
  Nat.mul (nat_lit 2) ec4053_686_1_212

@[reducible] noncomputable def ec4053_686_1_248 :
    Nat :=
  ec4053_686_1_122 ec4053_686_1_66

theorem ec4053_686_1_249 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_25 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec4053_686_1_25 g) ec4053_686_1_43)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec4053_686_1_25 g) ec4053_686_1_43)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec4053_686_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_25 g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_25 g) → @LE.le.{0} Real Real.instLE (ec4053_686_1_25 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec4053_686_1_25 g) ec4053_686_1_43) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec4053_686_1_25 g) ec4053_686_1_43 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec4053_686_1_258 :
    Nat :=
  ec4053_686_1_165 ec4053_686_1_68

@[reducible] noncomputable def ec4053_686_1_262 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_686_1_224

@[reducible] noncomputable def ec4053_686_1_264 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4053_686_1_230

@[reducible] noncomputable def ec4053_686_1_267 :
    Nat :=
  ec4053_686_1_164 ec4053_686_1_68

@[reducible] noncomputable def ec4053_686_1_269 :
    Nat :=
  Nat.mul (nat_lit 32) ec4053_686_1_228

@[reducible] noncomputable def ec4053_686_1_270 :
    Nat :=
  ec4053_686_1_165 ec4053_686_1_99

@[reducible] noncomputable def ec4053_686_1_275 :
    Nat :=
  ec4053_686_1_164 ec4053_686_1_99

@[reducible] noncomputable def ec4053_686_1_278 :
    Nat :=
  ec4053_686_1_22 ec4053_686_1_262

@[reducible] noncomputable def ec4053_686_1_279 :
    Nat :=
  Nat.add ec4053_686_1_141 ec4053_686_1_139

@[reducible] noncomputable def ec4053_686_1_280 :
    Nat :=
  Nat.mul (nat_lit 32) ec4053_686_1_275

@[reducible] noncomputable def ec4053_686_1_283 :
    Nat :=
  Nat.add ec4053_686_1_149 ec4053_686_1_148

@[reducible] noncomputable def ec4053_686_1_294 :
    Nat :=
  Nat.add ec4053_686_1_208 ec4053_686_1_153

@[reducible] noncomputable def ec4053_686_1_297 :
    Nat :=
  Nat.add ec4053_686_1_135 ec4053_686_1_208

@[reducible] noncomputable def ec4053_686_1_302 :
    Nat :=
  Nat.add ec4053_686_1_190 ec4053_686_1_146

theorem ec4053_686_1_305 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec4053_686_1_293 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_293 g)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_293 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec4053_686_1_293 g))) (And (@LT.lt.{0} Real Real.instLT (ec4053_686_1_293 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec4053_686_1_293 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_293 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec4053_686_1_293 g))) (@LE.le.{0} Real Real.instLE (ec4053_686_1_293 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec4053_686_1_293 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec4053_686_1_293 g)

@[reducible] noncomputable def ec4053_686_1_308 :
    Nat :=
  Nat.add ec4053_686_1_210 ec4053_686_1_179

@[reducible] noncomputable def ec4053_686_1_317 :
    Nat :=
  Nat.add ec4053_686_1_192 ec4053_686_1_232

theorem ec4053_686_1_322 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_282 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_282 g) → @LT.lt.{0} Real Real.instLT (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4053_686_1_282 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4053_686_1_282 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_282 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_282 g) → @LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_282 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_282 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_282 g) → @LE.le.{0} Real Real.instLE (ec4053_686_1_282 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_282 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_282 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec4053_686_1_282 g) (ec4053_686_1_36 T)

theorem ec4053_686_1_327 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_282 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_282 g) → @LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_282 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_282 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_282 g) → @LE.le.{0} Real Real.instLE (ec4053_686_1_282 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_36 T) → @LE.le.{0} Real Real.instLE (ec4053_686_1_36 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_282 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_282 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T)))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ (ec4053_686_1_322 g T).2.2.2.2

@[reducible] noncomputable def ec4053_686_1_331 :
    Nat :=
  Nat.add ec4053_686_1_174 ec4053_686_1_269

@[reducible] noncomputable def ec4053_686_1_332 :
    Nat :=
  Nat.add ec4053_686_1_245 ec4053_686_1_248

@[reducible] noncomputable def ec4053_686_1_334 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec4053_686_1_317

@[reducible] noncomputable def ec4053_686_1_344 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec4053_686_1_331

@[reducible] noncomputable def ec4053_686_1_346 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_332

theorem ec4053_686_1_348 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) {b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec4053_686_1_87 (ec4053_686_1_252 g T a) ec4053_686_1_81) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec4053_686_1_87 (ec4053_686_1_252 g T a) ec4053_686_1_81) c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @LE.le.trans.{0} Real Real.instPreorder (ec4053_686_1_87 (ec4053_686_1_252 g T a) ec4053_686_1_81)

@[reducible] noncomputable def ec4053_686_1_353 :
    Nat :=
  Nat.add ec4053_686_1_270 ec4053_686_1_236

@[reducible] noncomputable def ec4053_686_1_360 :
    Nat :=
  Nat.add ec4053_686_1_235 ec4053_686_1_280

@[reducible] noncomputable def ec4053_686_1_365 :
    Nat :=
  Nat.add ec4053_686_1_302 ec4053_686_1_237

@[reducible] noncomputable def ec4053_686_1_366 :
    Nat :=
  Nat.add ec4053_686_1_233 ec4053_686_1_294

theorem ec4053_686_1_373 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec4053_686_1_370 g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_370 g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec4053_686_1_370 g)

theorem ec4053_686_1_377 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec4053_686_1_343 g T) ec4053_686_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_343 g T) ec4053_686_1_81) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec4053_686_1_343 g T) ec4053_686_1_81

theorem ec4053_686_1_380 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_225 g T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_312 g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_225 g T) → @LT.lt.{0} Real Real.instLT (ec4053_686_1_312 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4053_686_1_225 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_312 g) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec4053_686_1_225 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec4053_686_1_312 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_225 g T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_312 g) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_225 g T) → @LE.le.{0} Real Real.instLE (ec4053_686_1_312 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_225 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_312 g) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec4053_686_1_225 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec4053_686_1_312 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_225 g T) → @LE.le.{0} Real Real.instLE (ec4053_686_1_225 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec4053_686_1_312 g) → @LE.le.{0} Real Real.instLE (ec4053_686_1_312 g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_225 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_312 g)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_225 g T) (ec4053_686_1_312 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_225 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_312 g)))))))))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec4053_686_1_225 g T) (ec4053_686_1_312 g)

@[reducible] noncomputable def ec4053_686_1_381 :
    Nat :=
  Nat.add ec4053_686_1_264 ec4053_686_1_308

theorem ec4053_686_1_394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ (ec4053_686_1_327 g T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec4053_686_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules T).1

@[reducible] noncomputable def ec4053_686_1_404 :
    Nat :=
  ec4053_686_1_22 ec4053_686_1_381

@[reducible] noncomputable def ec4053_686_1_412 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410

@[reducible] noncomputable def ec4053_686_1_416 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410

@[reducible] noncomputable def ec4053_686_1_419 :
    Nat :=
  ec4053_686_1_412 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_420 :
    Nat :=
  Nat.add ec4053_686_1_353 ec4053_686_1_267

@[reducible] noncomputable def ec4053_686_1_421 :
    Nat :=
  Nat.add ec4053_686_1_207 ec4053_686_1_365

@[reducible] noncomputable def ec4053_686_1_422 :
    Nat :=
  ec4053_686_1_416 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_425 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_686_1_419

@[reducible] noncomputable def ec4053_686_1_427 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_10

@[reducible] noncomputable def ec4053_686_1_430 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_10

theorem ec4053_686_1_431 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec4053_686_1_426 g)) (ec4053_686_1_426 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec4053_686_1_426 g)

@[reducible] noncomputable def ec4053_686_1_433 :
    Nat :=
  ec4053_686_1_22 ec4053_686_1_420

@[reducible] noncomputable def ec4053_686_1_434 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_48

@[reducible] noncomputable def ec4053_686_1_435 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_48

@[reducible] noncomputable def ec4053_686_1_438 :
    Nat :=
  ec4053_686_1_26 ec4053_686_1_425

@[reducible] noncomputable def ec4053_686_1_439 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_95

theorem ec4053_686_1_440 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T) ec4053_686_1_46 (ec4053_686_1_418 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T)

theorem ec4053_686_1_441 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_46 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T)

theorem ec4053_686_1_443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_46 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T)

@[reducible] noncomputable def ec4053_686_1_444 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_95

@[reducible] noncomputable def ec4053_686_1_445 :
    Nat :=
  Nat.mul (nat_lit 3) ec4053_686_1_435

theorem ec4053_686_1_447 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_442 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_442 g T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_442 g T) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_686_1_442 g T)

@[reducible] noncomputable def ec4053_686_1_448 :
    Nat :=
  Nat.mul (nat_lit 1) ec4053_686_1_444

@[reducible] noncomputable def ec4053_686_1_451 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_160

@[reducible] noncomputable def ec4053_686_1_452 :
    Nat :=
  Nat.mul (nat_lit 594) ec4053_686_1_439

@[reducible] noncomputable def ec4053_686_1_455 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_160

@[reducible] noncomputable def ec4053_686_1_467 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_185

theorem ec4053_686_1_468 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_92 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g)

theorem ec4053_686_1_469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g) ec4053_686_1_92 (ec4053_686_1_423 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g)

@[reducible] noncomputable def ec4053_686_1_471 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_185

theorem ec4053_686_1_475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g)

theorem ec4053_686_1_476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_92 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g)

theorem ec4053_686_1_479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_470 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_470 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_686_1_470 g)

theorem ec4053_686_1_483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_470 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_470 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_686_1_470 g)

theorem ec4053_686_1_484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436

theorem ec4053_686_1_485 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436

@[reducible] noncomputable def ec4053_686_1_486 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_229

@[reducible] noncomputable def ec4053_686_1_487 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_229

theorem ec4053_686_1_488 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436 ec4053_686_1_62 ec4053_686_1_436 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436

@[reducible] noncomputable def ec4053_686_1_492 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_256

@[reducible] noncomputable def ec4053_686_1_494 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_256

@[reducible] noncomputable def ec4053_686_1_495 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_276

@[reducible] noncomputable def ec4053_686_1_496 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_276

@[reducible] noncomputable def ec4053_686_1_497 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_281

@[reducible] noncomputable def ec4053_686_1_500 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_281

@[reducible] noncomputable def ec4053_686_1_501 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_295

@[reducible] noncomputable def ec4053_686_1_502 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_686_1_500

@[reducible] noncomputable def ec4053_686_1_503 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_295

@[reducible] noncomputable def ec4053_686_1_504 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_311

@[reducible] noncomputable def ec4053_686_1_506 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_311

@[reducible] noncomputable def ec4053_686_1_507 :
    Nat :=
  Nat.add ec4053_686_1_278 ec4053_686_1_433

@[reducible] noncomputable def ec4053_686_1_509 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_321

@[reducible] noncomputable def ec4053_686_1_510 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_686_1_506

@[reducible] noncomputable def ec4053_686_1_511 :
    Nat :=
  Nat.mul (nat_lit 256) ec4053_686_1_504

@[reducible] noncomputable def ec4053_686_1_512 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_321

@[reducible] noncomputable def ec4053_686_1_513 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_328

@[reducible] noncomputable def ec4053_686_1_514 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_328

@[reducible] noncomputable def ec4053_686_1_525 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_338

@[reducible] noncomputable def ec4053_686_1_526 :
    Nat :=
  Nat.mul (nat_lit 4) ec4053_686_1_513

@[reducible] noncomputable def ec4053_686_1_529 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_338

@[reducible] noncomputable def ec4053_686_1_533 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_355

@[reducible] noncomputable def ec4053_686_1_534 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_355

@[reducible] noncomputable def ec4053_686_1_536 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_359

@[reducible] noncomputable def ec4053_686_1_537 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_359

@[reducible] noncomputable def ec4053_686_1_538 :
    Nat :=
  Nat.mul (nat_lit 100) ec4053_686_1_534

@[reducible] noncomputable def ec4053_686_1_539 :
    Nat :=
  Nat.mul (nat_lit 2) ec4053_686_1_533

@[reducible] noncomputable def ec4053_686_1_541 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_368

@[reducible] noncomputable def ec4053_686_1_542 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_368

@[reducible] noncomputable def ec4053_686_1_543 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_375

@[reducible] noncomputable def ec4053_686_1_544 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_375

@[reducible] noncomputable def ec4053_686_1_545 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_382

@[reducible] noncomputable def ec4053_686_1_547 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_382

@[reducible] noncomputable def ec4053_686_1_549 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_399

@[reducible] noncomputable def ec4053_686_1_550 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_399

@[reducible] noncomputable def ec4053_686_1_551 :
    Nat :=
  ec4053_686_1_412 ec4053_686_1_407

@[reducible] noncomputable def ec4053_686_1_552 :
    Nat :=
  ec4053_686_1_416 ec4053_686_1_407

theorem ec4053_686_1_555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_96 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T)

theorem ec4053_686_1_556 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T)

theorem ec4053_686_1_557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T) ec4053_686_1_96 (ec4053_686_1_546 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T)

theorem ec4053_686_1_558 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 565444736) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 565444736) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 565444736) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_96 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T)

theorem ec4053_686_1_559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_554 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_554 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_686_1_554 g T)

theorem ec4053_686_1_560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_554 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_554 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_686_1_554 g T)

theorem ec4053_686_1_561 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_554 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_554 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_686_1_554 g T)

theorem ec4053_686_1_564 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec4053_686_1_370 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec4053_686_1_312 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec4053_686_1_370 g) (ec4053_686_1_312 g) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec4053_686_1_81 (ec4053_686_1_312 g) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

@[reducible] noncomputable def ec4053_686_1_565 :
    Nat :=
  Nat.add ec4053_686_1_422 ec4053_686_1_444

theorem ec4053_686_1_566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T) ec4053_686_1_137 (ec4053_686_1_553 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T)

theorem ec4053_686_1_567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_137 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T)

theorem ec4053_686_1_568 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T)

theorem ec4053_686_1_570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_137 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T)

theorem ec4053_686_1_571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_569 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_569 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_686_1_569 g T)

theorem ec4053_686_1_572 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_569 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_569 g T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_686_1_569 g T)

@[reducible] noncomputable def ec4053_686_1_573 :
    Nat :=
  Nat.add ec4053_686_1_427 ec4053_686_1_445

theorem ec4053_686_1_574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_686_1_569 g T)

theorem ec4053_686_1_575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_569 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_686_1_569 g T)

theorem ec4053_686_1_576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_569 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_569 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_686_1_569 g T)

@[reducible] noncomputable def ec4053_686_1_577 :
    Nat :=
  ec4053_686_1_26 ec4053_686_1_565

theorem ec4053_686_1_578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T) ec4053_686_1_97 (ec4053_686_1_562 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T)

theorem ec4053_686_1_579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_97 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T)

theorem ec4053_686_1_580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T)

theorem ec4053_686_1_581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T) ec4053_686_1_89 (ec4053_686_1_563 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T)

theorem ec4053_686_1_582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_97 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T)

theorem ec4053_686_1_584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_89 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T)

theorem ec4053_686_1_586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T)

theorem ec4053_686_1_587 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_89 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T)

theorem ec4053_686_1_588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_585 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_585 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_585 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_686_1_585 g T)

theorem ec4053_686_1_589 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_585 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4053_686_1_585 g T)

@[reducible] noncomputable def ec4053_686_1_590 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_573

theorem ec4053_686_1_593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_554 g T) ec4053_686_1_81 ec4053_686_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_554 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4053_686_1_81) (Nat.mul n ec4053_686_1_134) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_559 g T ec4053_686_1_81 ec4053_686_1_134

@[reducible] noncomputable def ec4053_686_1_594 :
    Nat :=
  Nat.add ec4053_686_1_439 ec4053_686_1_497

@[reducible] noncomputable def ec4053_686_1_595 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 55039)) ec4053_686_1_594

@[reducible] noncomputable def ec4053_686_1_596 :
    Nat :=
  Nat.add ec4053_686_1_495 ec4053_686_1_487

@[reducible] noncomputable def ec4053_686_1_597 :
    Nat :=
  Nat.add ec4053_686_1_434 ec4053_686_1_509

@[reducible] noncomputable def ec4053_686_1_598 :
    Nat :=
  ec4053_686_1_21 ec4053_686_1_597

@[reducible] noncomputable def ec4053_686_1_599 :
    Nat :=
  ec4053_686_1_17 ec4053_686_1_596

@[reducible] noncomputable def ec4053_686_1_600 :
    Nat :=
  Nat.add ec4053_686_1_452 ec4053_686_1_511

@[reducible] noncomputable def ec4053_686_1_601 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 214)) ec4053_686_1_600

@[reducible] noncomputable def ec4053_686_1_602 :
    Nat :=
  Nat.add ec4053_686_1_486 ec4053_686_1_513

@[reducible] noncomputable def ec4053_686_1_603 :
    Nat :=
  Nat.add ec4053_686_1_502 ec4053_686_1_501

@[reducible] noncomputable def ec4053_686_1_604 :
    Nat :=
  Nat.add ec4053_686_1_451 ec4053_686_1_537

@[reducible] noncomputable def ec4053_686_1_605 :
    Nat :=
  ec4053_686_1_17 ec4053_686_1_602

@[reducible] noncomputable def ec4053_686_1_607 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_604

@[reducible] noncomputable def ec4053_686_1_608 :
    Nat :=
  Nat.add ec4053_686_1_430 ec4053_686_1_551

@[reducible] noncomputable def ec4053_686_1_609 :
    Nat :=
  Nat.add ec4053_686_1_510 ec4053_686_1_503

@[reducible] noncomputable def ec4053_686_1_610 :
    Nat :=
  Nat.add ec4053_686_1_536 ec4053_686_1_492

@[reducible] noncomputable def ec4053_686_1_611 :
    Nat :=
  Nat.add ec4053_686_1_547 ec4053_686_1_448

@[reducible] noncomputable def ec4053_686_1_612 :
    Nat :=
  ec4053_686_1_17 ec4053_686_1_609

@[reducible] noncomputable def ec4053_686_1_613 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_608

@[reducible] noncomputable def ec4053_686_1_614 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_610

@[reducible] noncomputable def ec4053_686_1_615 :
    Nat :=
  Nat.add ec4053_686_1_512 ec4053_686_1_526

@[reducible] noncomputable def ec4053_686_1_616 :
    Nat :=
  Nat.add ec4053_686_1_471 ec4053_686_1_552

theorem ec4053_686_1_617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T) ec4053_686_1_4 ec4053_686_1_177 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T) ec4053_686_1_4 (ec4053_686_1_343 g T) ec4053_686_1_177 (ec4053_686_1_440 g T)

@[reducible] noncomputable def ec4053_686_1_618 :
    Nat :=
  ec4053_686_1_21 ec4053_686_1_615

@[reducible] noncomputable def ec4053_686_1_619 :
    Nat :=
  Nat.add ec4053_686_1_514 ec4053_686_1_533

@[reducible] noncomputable def ec4053_686_1_621 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6271)) ec4053_686_1_619

@[reducible] noncomputable def ec4053_686_1_622 :
    Nat :=
  Nat.add ec4053_686_1_538 ec4053_686_1_525

@[reducible] noncomputable def ec4053_686_1_623 :
    Nat :=
  Nat.add ec4053_686_1_529 ec4053_686_1_541

@[reducible] noncomputable def ec4053_686_1_625 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_622

@[reducible] noncomputable def ec4053_686_1_627 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_623

@[reducible] noncomputable def ec4053_686_1_630 :
    Nat :=
  Nat.add ec4053_686_1_543 ec4053_686_1_542

@[reducible] noncomputable def ec4053_686_1_632 :
    Nat :=
  Nat.add ec4053_686_1_550 ec4053_686_1_539

theorem ec4053_686_1_634 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436 ec4053_686_1_3 ec4053_686_1_203 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436 ec4053_686_1_3 ec4053_686_1_369 ec4053_686_1_203 ec4053_686_1_488

@[reducible] noncomputable def ec4053_686_1_635 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_632

@[reducible] noncomputable def ec4053_686_1_636 :
    Nat :=
  Nat.add ec4053_686_1_549 ec4053_686_1_544

@[reducible] noncomputable def ec4053_686_1_637 :
    Nat :=
  Nat.add ec4053_686_1_601 ec4053_686_1_438

@[reducible] noncomputable def ec4053_686_1_638 :
    Nat :=
  Nat.add ec4053_686_1_603 ec4053_686_1_496

@[reducible] noncomputable def ec4053_686_1_639 :
    Nat :=
  ec4053_686_1_17 ec4053_686_1_638

@[reducible] noncomputable def ec4053_686_1_640 :
    Nat :=
  Nat.add ec4053_686_1_494 ec4053_686_1_611

@[reducible] noncomputable def ec4053_686_1_641 :
    Nat :=
  Nat.add ec4053_686_1_616 ec4053_686_1_455

@[reducible] noncomputable def ec4053_686_1_642 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_641

@[reducible] noncomputable def ec4053_686_1_643 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_640

theorem ec4053_686_1_646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213700) ec4053_686_1_46 (ec4053_686_1_418 g T)) ec4053_686_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_46 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_443 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213700)) (ec4053_686_1_617 g T)

@[reducible] noncomputable def ec4053_686_1_648 :
    Nat :=
  Nat.add ec4053_686_1_630 ec4053_686_1_467

@[reducible] noncomputable def ec4053_686_1_649 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_648

@[reducible] noncomputable def ec4053_686_1_655 :
    Nat :=
  Nat.add ec4053_686_1_577 ec4053_686_1_618

@[reducible] noncomputable def ec4053_686_1_656 :
    Nat :=
  Nat.add ec4053_686_1_545 ec4053_686_1_636

@[reducible] noncomputable def ec4053_686_1_657 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_656

@[reducible] noncomputable def ec4053_686_1_658 :
    Nat :=
  Nat.add ec4053_686_1_607 ec4053_686_1_599

theorem ec4053_686_1_659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T) ec4053_686_1_47 (ec4053_686_1_417 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_556 g T ec4053_686_1_47 (ec4053_686_1_357 g T) (ec4053_686_1_417 g T) (ec4053_686_1_557 g T)

@[reducible] noncomputable def ec4053_686_1_661 :
    Nat :=
  Nat.add ec4053_686_1_605 ec4053_686_1_621

theorem ec4053_686_1_662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T) ec4053_686_1_99 (ec4053_686_1_493 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_568 g T ec4053_686_1_99 (ec4053_686_1_299 g) (ec4053_686_1_493 g T) (ec4053_686_1_566 g T)

theorem ec4053_686_1_664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T) ec4053_686_1_52 (ec4053_686_1_415 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_580 g T ec4053_686_1_52 (ec4053_686_1_405 g T) (ec4053_686_1_415 g T) (ec4053_686_1_578 g T)

theorem ec4053_686_1_665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T) ec4053_686_1_54 (ec4053_686_1_413 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_586 g T ec4053_686_1_54 (ec4053_686_1_405 g T) (ec4053_686_1_413 g T) (ec4053_686_1_581 g T)

@[reducible] noncomputable def ec4053_686_1_667 :
    Nat :=
  Nat.add ec4053_686_1_635 ec4053_686_1_613

@[reducible] noncomputable def ec4053_686_1_668 :
    Nat :=
  Nat.add ec4053_686_1_639 ec4053_686_1_595

@[reducible] noncomputable def ec4053_686_1_672 :
    Nat :=
  Nat.add ec4053_686_1_614 ec4053_686_1_643

theorem ec4053_686_1_674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_370 g) (ec4053_686_1_36 T)) (ec4053_686_1_491 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec4053_686_1_370 g) (ec4053_686_1_36 T) (ec4053_686_1_426 g) (ec4053_686_1_272 T) (ec4053_686_1_491 g T) (ec4053_686_1_373 g) (ec4053_686_1_60 T) (ec4053_686_1_61 T (ec4053_686_1_426 g) ec4053_686_1_81 (ec4053_686_1_426 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec4053_686_1_426 g)))

@[reducible] noncomputable def ec4053_686_1_675 :
    Nat :=
  Nat.add ec4053_686_1_590 ec4053_686_1_658

@[reducible] noncomputable def ec4053_686_1_677 :
    Nat :=
  Nat.add ec4053_686_1_598 ec4053_686_1_655

theorem ec4053_686_1_679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T) ec4053_686_1_1 ec4053_686_1_205 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_556 g T ec4053_686_1_1 (ec4053_686_1_343 g T) ec4053_686_1_205 (ec4053_686_1_659 g T)

@[reducible] noncomputable def ec4053_686_1_681 :
    Nat :=
  Nat.add ec4053_686_1_612 ec4053_686_1_661

theorem ec4053_686_1_682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T) ec4053_686_1_6 ec4053_686_1_171 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_580 g T ec4053_686_1_6 (ec4053_686_1_343 g T) ec4053_686_1_171 (ec4053_686_1_664 g T)

theorem ec4053_686_1_683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec4053_686_1_89 (ec4053_686_1_563 g T) ec4053_686_1_18 ec4053_686_1_186 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_586 g T ec4053_686_1_18 (ec4053_686_1_343 g T) ec4053_686_1_186 (ec4053_686_1_665 g T)

theorem ec4053_686_1_684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_686_1_97 (ec4053_686_1_562 g T)) (ec4053_686_1_343 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_97 ec4053_686_1_6) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_579 g T ec4053_686_1_6 (ec4053_686_1_343 g T) ec4053_686_1_171 (ec4053_686_1_664 g T)

theorem ec4053_686_1_685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T) ec4053_686_1_68 (ec4053_686_1_306 T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_568 g T ec4053_686_1_68 (ec4053_686_1_357 g T) (ec4053_686_1_306 T) (ec4053_686_1_662 g T)

@[reducible] noncomputable def ec4053_686_1_687 :
    Nat :=
  Nat.add ec4053_686_1_625 ec4053_686_1_667

@[reducible] noncomputable def ec4053_686_1_688 :
    Nat :=
  Nat.add ec4053_686_1_657 ec4053_686_1_649

theorem ec4053_686_1_689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 565444736) ec4053_686_1_96 (ec4053_686_1_546 g T)) ec4053_686_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_96 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_555 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 565444736)) (ec4053_686_1_679 g T)

@[reducible] noncomputable def ec4053_686_1_692 :
    Nat :=
  Nat.add ec4053_686_1_642 ec4053_686_1_672

@[reducible] noncomputable def ec4053_686_1_693 :
    Nat :=
  Nat.add ec4053_686_1_637 ec4053_686_1_677

theorem ec4053_686_1_694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec4053_686_1_137 (ec4053_686_1_553 g T) ec4053_686_1_0 ec4053_686_1_187 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_568 g T ec4053_686_1_0 (ec4053_686_1_73 T) ec4053_686_1_187 (ec4053_686_1_685 g T)

@[reducible] noncomputable def ec4053_686_1_696 :
    Nat :=
  Nat.add ec4053_686_1_627 ec4053_686_1_688

@[reducible] noncomputable def ec4053_686_1_699 :
    Nat :=
  Nat.add ec4053_686_1_668 ec4053_686_1_681

@[reducible] noncomputable def ec4053_686_1_701 :
    Nat :=
  Nat.add ec4053_686_1_687 ec4053_686_1_675

theorem ec4053_686_1_704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)

theorem ec4053_686_1_706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)

theorem ec4053_686_1_707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2023152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2023152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2023152) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)

theorem ec4053_686_1_708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_410 (ec4053_686_1_703 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)

theorem ec4053_686_1_709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_686_1_705 g T)

theorem ec4053_686_1_712 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_686_1_705 g T)

theorem ec4053_686_1_713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4053_686_1_705 g T)

theorem ec4053_686_1_714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_686_1_705 g T)

theorem ec4053_686_1_718 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4053_686_1_705 g T)

@[reducible] noncomputable def ec4053_686_1_719 :
    Nat :=
  Nat.add ec4053_686_1_696 ec4053_686_1_692

@[reducible] noncomputable def ec4053_686_1_720 :
    Nat :=
  Nat.add ec4053_686_1_693 ec4053_686_1_701

theorem ec4053_686_1_721 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_369 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec4053_686_1_62 ec4053_686_1_436 (Nat.add ec4053_686_1_215 ec4053_686_1_283) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_369 (nat_lit 0) (ec4053_686_1_82 ec4053_686_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4053_686_1_489) (ec4053_686_1_484 ec4053_686_1_3 ec4053_686_1_369 ec4053_686_1_203 ec4053_686_1_488) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_686_1_489 ec4053_686_1_215 ec4053_686_1_283 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_686_1_489 ec4053_686_1_144 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4053_686_1_489 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_81 (nat_lit 0) ec4053_686_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4053_686_1_489) (ec4053_686_1_485 (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec4053_686_1_634) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4053_686_1_489 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec4053_686_1_81) ec4053_686_1_369 ec4053_686_1_149 ec4053_686_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_686_1_489 ec4053_686_1_81 ec4053_686_1_98 (nat_lit 10000000000) (ec4053_686_1_484 (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec4053_686_1_634)) (ec4053_686_1_485 ec4053_686_1_3 ec4053_686_1_369 ec4053_686_1_203 ec4053_686_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4053_686_1_369 ec4053_686_1_81 Bool.false (nat_lit 10000000000) (nat_lit 0) ec4053_686_1_340)))

theorem ec4053_686_1_722 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_369 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec4053_686_1_721 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g)

theorem ec4053_686_1_724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec4053_686_1_722 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g)

theorem ec4053_686_1_726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec4053_686_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec4053_686_1_219 g).1 (ec4053_686_1_724 g)

theorem ec4053_686_1_727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_686_1_285 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec4053_686_1_726 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_big g)

theorem ec4053_686_1_728 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec4053_686_1_293 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec4053_686_1_305 g).2.1 ((ec4053_686_1_249 g).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_686_1_287 g) (ec4053_686_1_25 g) ((ec4053_686_1_220 g).1 (ec4053_686_1_722 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec4053_686_1_25 g) (ec4053_686_1_287 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale_S g))))

theorem ec4053_686_1_729 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_36 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec4053_686_1_119 g T).1 (ec4053_686_1_654 T hT) (ec4053_686_1_727 g)

theorem ec4053_686_1_730 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4053_686_1_282 g) (ec4053_686_1_36 T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_282 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4053_686_1_36 T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec4053_686_1_327 g T).2.2.2.2.2.2.1 ((ec4053_686_1_322 g T).1 ((ec4053_686_1_221 g).1 (ec4053_686_1_724 g)) (ec4053_686_1_654 T hT))

@[reducible] noncomputable def ec4053_686_1_731 :
    Nat :=
  Nat.add ec4053_686_1_699 ec4053_686_1_719

theorem ec4053_686_1_732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_407 (ec4053_686_1_702 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_407 (ec4053_686_1_316 g) (ec4053_686_1_702 g T) (ec4053_686_1_708 g T)

theorem ec4053_686_1_733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_399 (ec4053_686_1_700 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_399 (ec4053_686_1_299 g) (ec4053_686_1_700 g T) (ec4053_686_1_732 g T)

theorem ec4053_686_1_734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_382 (ec4053_686_1_698 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_382 (ec4053_686_1_357 g T) (ec4053_686_1_698 g T) (ec4053_686_1_733 g T)

theorem ec4053_686_1_735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_375 (ec4053_686_1_697 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_375 (ec4053_686_1_73 T) (ec4053_686_1_697 g T) (ec4053_686_1_734 g T)

theorem ec4053_686_1_736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_368 (ec4053_686_1_695 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_368 (ec4053_686_1_33 g) (ec4053_686_1_695 g T) (ec4053_686_1_735 g T)

theorem ec4053_686_1_739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_465 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_359) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_359 (ec4053_686_1_465 g T) (ec4053_686_1_691 g T) (ec4053_686_1_736 g T)

theorem ec4053_686_1_741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_359 (ec4053_686_1_691 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_359 (ec4053_686_1_465 g T) (ec4053_686_1_691 g T) (ec4053_686_1_736 g T)

theorem ec4053_686_1_744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_411 g T) ec4053_686_1_492 → @LT.lt.{0} Real Real.instLT (ec4053_686_1_465 g T) (ec4053_686_1_411 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_536 ec4053_686_1_492) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_712 g T (ec4053_686_1_465 g T) (ec4053_686_1_411 g T) ec4053_686_1_536 ec4053_686_1_492 (ec4053_686_1_739 g T)

theorem ec4053_686_1_746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_355 (ec4053_686_1_690 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_355 (ec4053_686_1_39 g) (ec4053_686_1_690 g T) (ec4053_686_1_741 g T)

theorem ec4053_686_1_751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_338 (ec4053_686_1_686 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_338 (ec4053_686_1_298 g) (ec4053_686_1_686 g T) (ec4053_686_1_746 g T)

theorem ec4053_686_1_758 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_328 (ec4053_686_1_680 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_328 (ec4053_686_1_34 g) (ec4053_686_1_680 g T) (ec4053_686_1_751 g T)

theorem ec4053_686_1_767 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_321 (ec4053_686_1_678 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_321 (ec4053_686_1_300 g) (ec4053_686_1_678 g T) (ec4053_686_1_758 g T)

theorem ec4053_686_1_770 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_311 (ec4053_686_1_673 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_311 ec4053_686_1_30 (ec4053_686_1_673 g T) (ec4053_686_1_767 g T)

theorem ec4053_686_1_779 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_295 (ec4053_686_1_669 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_295 ec4053_686_1_28 (ec4053_686_1_669 g T) (ec4053_686_1_770 g T)

theorem ec4053_686_1_791 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_281 (ec4053_686_1_663 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_281 ec4053_686_1_29 (ec4053_686_1_663 g T) (ec4053_686_1_779 g T)

theorem ec4053_686_1_797 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_276 (ec4053_686_1_660 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_276 ec4053_686_1_31 (ec4053_686_1_660 g T) (ec4053_686_1_791 g T)

theorem ec4053_686_1_805 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_411 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_256) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_256 (ec4053_686_1_411 g T) (ec4053_686_1_647 g T) (ec4053_686_1_797 g T)

theorem ec4053_686_1_806 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_256 (ec4053_686_1_647 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_256 (ec4053_686_1_411 g T) (ec4053_686_1_647 g T) (ec4053_686_1_797 g T)

theorem ec4053_686_1_808 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_229 (ec4053_686_1_629 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_229 ec4053_686_1_379 (ec4053_686_1_629 g T) (ec4053_686_1_806 g T)

theorem ec4053_686_1_813 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_185 (ec4053_686_1_606 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_185 (ec4053_686_1_265 g T) (ec4053_686_1_606 g T) (ec4053_686_1_808 g T)

theorem ec4053_686_1_815 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_265 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_185) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_185 (ec4053_686_1_265 g T) (ec4053_686_1_606 g T) (ec4053_686_1_808 g T)

theorem ec4053_686_1_821 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_409 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_160) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_160 (ec4053_686_1_409 g T) (ec4053_686_1_540 g) (ec4053_686_1_813 g T)

theorem ec4053_686_1_822 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_316 g)) ec4053_686_1_552 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_265 g T) (ec4053_686_1_316 g))) (Nat.add ec4053_686_1_471 ec4053_686_1_552) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_718 g T (ec4053_686_1_265 g T) (ec4053_686_1_316 g) ec4053_686_1_471 ec4053_686_1_552 (ec4053_686_1_815 g T)

theorem ec4053_686_1_840 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_265 g T) (ec4053_686_1_316 g))) (Nat.add ec4053_686_1_471 ec4053_686_1_552) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_822 g T (ec4053_686_1_704 g T ec4053_686_1_407 (ec4053_686_1_316 g) (ec4053_686_1_702 g T) (ec4053_686_1_708 g T))

theorem ec4053_686_1_852 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_409 g T) ec4053_686_1_455 → @Eq.{1} Real (ec4053_686_1_409 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_265 g T) (ec4053_686_1_316 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_616 ec4053_686_1_455) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_265 g T) (ec4053_686_1_316 g)) (ec4053_686_1_409 g T) ec4053_686_1_616 ec4053_686_1_455 (ec4053_686_1_840 g T)

theorem ec4053_686_1_874 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT (ec4053_686_1_465 g T) (ec4053_686_1_411 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_536 ec4053_686_1_492) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_744 g T (ec4053_686_1_805 g T)

theorem ec4053_686_1_913 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_409 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_265 g T) (ec4053_686_1_316 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_616 ec4053_686_1_455) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_852 g T (ec4053_686_1_821 g T)

theorem ec4053_686_1_921 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_616 ec4053_686_1_455) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_913 g T ((ec4053_686_1_380 g T).2.2.2.2.2.2.2.2.2.2.1 ((ec4053_686_1_380 g T).1 (ec4053_686_1_729 g T hT) (ec4053_686_1_728 g)))

theorem ec4053_686_1_924 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_641) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_709 g T ec4053_686_1_641 Bool.false (nat_lit 63) (ec4053_686_1_921 g T hT)

theorem ec4053_686_1_926 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_672 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_642 ec4053_686_1_672) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_714 g T ec4053_686_1_642 ec4053_686_1_672 Bool.false Bool.true (ec4053_686_1_924 g T hT)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


