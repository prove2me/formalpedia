-- Prove2me | Definitions.hex_54.hex_d1.Def_OAIQ844VE270
-- name    : OAIQ844VE270
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:47:53.271332+00:00
-- url     : https://prove2.me/theorems/54d1e940-f468-5846-82ee-21787d10e770
-- title:
--   Definitions bundle OAIQ844VE270 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 464 declarations of OpenAI's Lean: 91 definitions and 373 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1008`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_226`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_244`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_253`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_259`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_274`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_280`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_289`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_294`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_296`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_297`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_300`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_309`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_316`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_334`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_343`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_346`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_365`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_367`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_368`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_371`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_375`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_384`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_394`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_396`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_398`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_410` and 51 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE253`, `OAIQ844VE254`, `OAIQ844VE255`, `OAIQ844VE256`, `OAIQ844VE257` and `OAIQ844VE258` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE277`, `OAIQ844VE278`, `OAIQ844VE282`, `OAIQ844VE284` and `OAIQ844VE285`.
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
import Mathlib.FieldTheory.Perfect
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_68.hex_dc.Def_OAIQ844VE253
import Definitions.hex_61.hex_26.Def_OAIQ844VE254
import Definitions.hex_6d.hex_8e.Def_OAIQ844VE255
import Definitions.hex_c2.hex_2b.Def_OAIQ844VE256
import Definitions.hex_e5.hex_68.Def_OAIQ844VE257
import Definitions.hex_4c.hex_4a.Def_OAIQ844VE258

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

theorem ec96553_3747_1_2880 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_3747_1_541 g T a)) (Nat.mul (nat_lit 2) ec96553_3747_1_1580) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2767 g T a (ec96553_3747_1_541 g T a) ec96553_3747_1_1580 (nat_lit 2) (ec96553_3747_1_2843 g T a)

theorem ec96553_3747_1_3576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_462 g) ec96553_3747_1_1345 → @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1311 ec96553_3747_1_1345) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a (ec96553_3747_1_163 g) (ec96553_3747_1_462 g) ec96553_3747_1_1311 ec96553_3747_1_1345 (ec96553_3747_1_3526 g T a)

theorem ec96553_3747_1_3674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_800 g T a) (ec96553_3747_1_557 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1475 ec96553_3747_1_1586) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3427 g T a (ec96553_3747_1_2880 g T a)

theorem ec96553_3747_1_3715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1475 ec96553_3747_1_1586) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3674 g T a (ec96553_3747_1_2598 g T a)

theorem ec96553_3747_1_3772 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2073) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2073 Bool.false (nat_lit 7) (ec96553_3747_1_3715 g T a)

theorem ec96553_3747_1_3816 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2077 ec96553_3747_1_2100) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2077 ec96553_3747_1_2100 Bool.false Bool.false (ec96553_3747_1_3772 g T a)

theorem ec96553_3747_1_3972 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468)) (Nat.mul (nat_lit 594) ec96553_3747_1_1007) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2708 g T a ec96553_3747_1_468 ec96553_3747_1_1007 (nat_lit 594) (ec96553_3747_1_3935 g T a)

theorem ec96553_3747_1_4004 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_226) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_103) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_103 ec96553_3747_1_226 (ec96553_3747_1_564 g T) (ec96553_3747_1_3962 g T a)

theorem ec96553_3747_1_4015 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_148 ec96553_3747_1_1195 → @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1026 ec96553_3747_1_1195) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2698 g T a ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_1026 ec96553_3747_1_1195 (ec96553_3747_1_3972 g T a)

theorem ec96553_3747_1_4044 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_843 ec96553_3747_1_6) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2675 g T a ec96553_3747_1_6 ec96553_3747_1_164 (ec96553_3747_1_454 g T) (ec96553_3747_1_4005 g T a)

theorem ec96553_3747_1_4055 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (ec96553_3747_1_154 T) ec96553_3747_1_1262 → @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_934 ec96553_3747_1_1262) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2698 g T a ec96553_3747_1_226 (ec96553_3747_1_154 T) ec96553_3747_1_934 ec96553_3747_1_1262 (ec96553_3747_1_4004 g T a)

theorem ec96553_3747_1_4098 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) ec96553_3747_1_468 ec96553_3747_1_1002 → @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_913 ec96553_3747_1_1002) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2707 g T a ec96553_3747_1_164 ec96553_3747_1_468 ec96553_3747_1_913 ec96553_3747_1_1002 (ec96553_3747_1_4044 g T a)

theorem ec96553_3747_1_4282 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2077 ec96553_3747_1_2100) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3816 g T a (ec96553_3747_1_3128 g T a)

theorem ec96553_3747_1_4286 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_462 g) (ec96553_3747_1_163 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1311 ec96553_3747_1_1345) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3576 g T a (ec96553_3747_1_3402 g T a)

theorem ec96553_3747_1_4290 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1311 ec96553_3747_1_1345) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4286 g T a (ec96553_3747_1_368 g)

theorem ec96553_3747_1_4302 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_194) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_194 ec96553_3747_1_468 (ec96553_3747_1_908 g T a) (ec96553_3747_1_4270 g T a)

theorem ec96553_3747_1_4313 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_1897) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1897 Bool.false (nat_lit 2097151) (ec96553_3747_1_4290 g T a)

theorem ec96553_3747_1_4334 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec96553_3747_1_468)) (Nat.mul (nat_lit 594) ec96553_3747_1_1040) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2760 g T a ec96553_3747_1_468 ec96553_3747_1_1040 (nat_lit 594) (ec96553_3747_1_4302 g T a)

theorem ec96553_3747_1_4338 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_89 ec96553_3747_1_1445 → @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1040 ec96553_3747_1_1445) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a ec96553_3747_1_468 ec96553_3747_1_89 ec96553_3747_1_1040 ec96553_3747_1_1445 (ec96553_3747_1_4302 g T a)

theorem ec96553_3747_1_4361 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_226) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 ec96553_3747_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a ec96553_3747_1_47 ec96553_3747_1_226 ec96553_3747_1_317 (ec96553_3747_1_4330 g T a)

theorem ec96553_3747_1_4368 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_148 ec96553_3747_1_1228 → @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1077 ec96553_3747_1_1228) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2766 g T a ec96553_3747_1_485 ec96553_3747_1_148 ec96553_3747_1_1077 ec96553_3747_1_1228 (ec96553_3747_1_4334 g T a)

theorem ec96553_3747_1_4382 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_3747_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec96553_3747_1_894 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2752 g T a (nat_lit 1) ec96553_3747_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18782552352)) (ec96553_3747_1_4360 g T a)

theorem ec96553_3747_1_4387 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (ec96553_3747_1_154 T) ec96553_3747_1_1281 → @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_951 ec96553_3747_1_1281) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2766 g T a ec96553_3747_1_226 (ec96553_3747_1_154 T) ec96553_3747_1_951 ec96553_3747_1_1281 (ec96553_3747_1_4361 g T a)

theorem ec96553_3747_1_4415 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) ec96553_3747_1_468 ec96553_3747_1_1049 → @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_925 ec96553_3747_1_1049) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2764 g T a ec96553_3747_1_164 ec96553_3747_1_468 ec96553_3747_1_925 ec96553_3747_1_1049 (ec96553_3747_1_4382 g T a)

theorem ec96553_3747_1_4477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2674 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_1397 ec96553_3747_1_893) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3255 g T a (ec96553_3747_1_4047 g T a)

theorem ec96553_3747_1_4490 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_638 (ec96553_3747_1_83 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1088 ec96553_3747_1_1280) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3866 g T a (ec96553_3747_1_3491 g T a)

theorem ec96553_3747_1_4505 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1088 ec96553_3747_1_1280) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4490 g T a (ec96553_3747_1_2651 g)

theorem ec96553_3747_1_4514 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 207618047)) ec96553_3747_1_1775) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1775 Bool.false (nat_lit 207618047) (ec96553_3747_1_4505 g T a)

theorem ec96553_3747_1_4533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_1719 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1805 ec96553_3747_1_1719) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_1805 ec96553_3747_1_1719 Bool.false Bool.false (ec96553_3747_1_4514 g T a)

theorem ec96553_3747_1_4577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_934 ec96553_3747_1_1262) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4055 g T a (ec96553_3747_1_3547 g T a)

theorem ec96553_3747_1_4580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_934 ec96553_3747_1_1262) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4577 g T a (ec96553_3747_1_2139 T hT)

theorem ec96553_3747_1_4597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 2097151)) ec96553_3747_1_1701) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1701 Bool.false (nat_lit 2097151) (ec96553_3747_1_4580 g T hT a)

theorem ec96553_3747_1_4620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1026 ec96553_3747_1_1195) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4015 g T a (ec96553_3747_1_3734 g T a)

theorem ec96553_3747_1_4622 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1023 ec96553_3747_1_1193) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4017 g T a (ec96553_3747_1_3733 g T a)

theorem ec96553_3747_1_4623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1026 ec96553_3747_1_1195) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4620 g T a ec96553_3747_1_344

theorem ec96553_3747_1_4624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1023 ec96553_3747_1_1193) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4622 g T a ec96553_3747_1_344

theorem ec96553_3747_1_4631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.mul (Nat.succ (nat_lit 2027519)) ec96553_3747_1_1713) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2700 g T a ec96553_3747_1_1713 Bool.false (nat_lit 2027519) (ec96553_3747_1_4624 g T a)

theorem ec96553_3747_1_4632 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 8110079)) ec96553_3747_1_1715) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1715 Bool.false (nat_lit 8110079) (ec96553_3747_1_4623 g T a)

theorem ec96553_3747_1_4653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec96553_3747_1_2755 g T a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_3747_1_800 g T a) ec96553_3747_1_164) (Nat.add ec96553_3747_1_1467 ec96553_3747_1_921) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3420 g T a (ec96553_3747_1_4383 g T a)

theorem ec96553_3747_1_4654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_89 ec96553_3747_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1040 ec96553_3747_1_1445) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4338 g T a (ec96553_3747_1_3504 g T a)

theorem ec96553_3747_1_4655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1040 ec96553_3747_1_1445) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4654 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec96553_3747_1_4664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 517472255)) ec96553_3747_1_1841) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1841 Bool.false (nat_lit 517472255) (ec96553_3747_1_4655 g T a)

theorem ec96553_3747_1_4674 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2061 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1863 ec96553_3747_1_2061) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_1863 ec96553_3747_1_2061 Bool.false Bool.false (ec96553_3747_1_4664 g T a)

theorem ec96553_3747_1_4676 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_913 ec96553_3747_1_1002) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4098 g T a (ec96553_3747_1_3936 g T a)

theorem ec96553_3747_1_4678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_913 ec96553_3747_1_1002) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4676 g T a ec96553_3747_1_586

theorem ec96553_3747_1_4687 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 6880985087)) ec96553_3747_1_1608) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_1608 Bool.false (nat_lit 6880985087) (ec96553_3747_1_4678 g T a)

theorem ec96553_3747_1_4690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1347 ec96553_3747_1_1763) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3387 g T a (ec96553_3747_1_4477 g T a)

theorem ec96553_3747_1_4695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1347 ec96553_3747_1_1763) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4690 g T a (ec96553_3747_1_910 g T a)

theorem ec96553_3747_1_4698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_1910 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1621 ec96553_3747_1_1910) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_1621 ec96553_3747_1_1910 Bool.false Bool.false (ec96553_3747_1_4687 g T a)

theorem ec96553_3747_1_4701 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2130) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2696 g T a ec96553_3747_1_2130 Bool.false (nat_lit 7) (ec96553_3747_1_4695 g T a)

theorem ec96553_3747_1_4775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_226 (ec96553_3747_1_154 T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_951 ec96553_3747_1_1281) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4387 g T a (ec96553_3747_1_3924 g T a)

theorem ec96553_3747_1_4780 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_951 ec96553_3747_1_1281) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4775 g T a (ec96553_3747_1_2139 T hT)

theorem ec96553_3747_1_4788 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 524287)) ec96553_3747_1_1725) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1725 Bool.false (nat_lit 524287) (ec96553_3747_1_4780 g T hT a)

theorem ec96553_3747_1_4797 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2242 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1750 ec96553_3747_1_2242) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_1750 ec96553_3747_1_2242 Bool.false Bool.false (ec96553_3747_1_4788 g T hT a)

theorem ec96553_3747_1_4809 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real Real.instLE ec96553_3747_1_485 ec96553_3747_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1077 ec96553_3747_1_1228) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4368 g T a (ec96553_3747_1_4138 g T a)

theorem ec96553_3747_1_4810 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1077 ec96553_3747_1_1228) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4809 g T a ec96553_3747_1_344

theorem ec96553_3747_1_4819 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 2027519)) ec96553_3747_1_1743) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1743 Bool.false (nat_lit 2027519) (ec96553_3747_1_4810 g T a)

theorem ec96553_3747_1_4823 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_1822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1761 ec96553_3747_1_1822) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_1761 ec96553_3747_1_1822 Bool.false Bool.false (ec96553_3747_1_4819 g T a)

theorem ec96553_3747_1_4840 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real ec96553_3747_1_468 ec96553_3747_1_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_925 ec96553_3747_1_1049) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4415 g T a (ec96553_3747_1_4303 g T a)

theorem ec96553_3747_1_4841 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_925 ec96553_3747_1_1049) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4840 g T a ec96553_3747_1_586

theorem ec96553_3747_1_4842 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @Eq.{1} Real (ec96553_3747_1_997 g T a) (ec96553_3747_1_907 g T a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1425 ec96553_3747_1_1835) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_3613 g T a (ec96553_3747_1_4653 g T a)

theorem ec96553_3747_1_4844 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1425 ec96553_3747_1_1835) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4842 g T a (ec96553_3747_1_910 g T a)

theorem ec96553_3747_1_4847 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 1720246271)) ec96553_3747_1_1627) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_1627 Bool.false (nat_lit 1720246271) (ec96553_3747_1_4841 g T a)

theorem ec96553_3747_1_4848 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.mul (Nat.succ (nat_lit 7)) ec96553_3747_1_2161) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2763 g T a ec96553_3747_1_2161 Bool.false (nat_lit 7) (ec96553_3747_1_4844 g T a)

theorem ec96553_3747_1_4853 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_1929 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1646 ec96553_3747_1_1929) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_1646 ec96553_3747_1_1929 Bool.false Bool.false (ec96553_3747_1_4847 g T a)

theorem ec96553_3747_1_4881 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1863 ec96553_3747_1_2061) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4674 g T a (ec96553_3747_1_3926 g T a)

theorem ec96553_3747_1_4893 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2332 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2288 ec96553_3747_1_2332) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2288 ec96553_3747_1_2332 Bool.false Bool.false (ec96553_3747_1_4881 g T a)

theorem ec96553_3747_1_4924 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1805 ec96553_3747_1_1719) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4533 g T a (ec96553_3747_1_4597 g T hT a)

theorem ec96553_3747_1_4928 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1621 ec96553_3747_1_1910) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4698 g T a (ec96553_3747_1_4313 g T a)

theorem ec96553_3747_1_4934 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2363 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2231 ec96553_3747_1_2363) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2231 ec96553_3747_1_2363 Bool.false Bool.false (ec96553_3747_1_4928 g T a)

theorem ec96553_3747_1_4944 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_1782 ec96553_3747_1_1733) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4570 g T a (ec96553_3747_1_4631 g T a)

theorem ec96553_3747_1_4945 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_1783 ec96553_3747_1_1734) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4569 g T a (ec96553_3747_1_4632 g T a)

theorem ec96553_3747_1_4947 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2234 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2230 ec96553_3747_1_2234) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2230 ec96553_3747_1_2234 Bool.false Bool.false (ec96553_3747_1_4944 g T a)

theorem ec96553_3747_1_4948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2233 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2235 ec96553_3747_1_2233) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2235 ec96553_3747_1_2233 Bool.false Bool.false (ec96553_3747_1_4945 g T a)

theorem ec96553_3747_1_4962 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2313 ec96553_3747_1_2347) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4820 g T a (ec96553_3747_1_4282 g T a)

theorem ec96553_3747_1_4970 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1750 ec96553_3747_1_2242) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4797 g T hT a (ec96553_3747_1_4550 g T a)

theorem ec96553_3747_1_4993 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2118 ec96553_3747_1_2140) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4764 g T a (ec96553_3747_1_4701 g T a)

theorem ec96553_3747_1_5000 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1646 ec96553_3747_1_1929) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4853 g T a (ec96553_3747_1_4628 g T a)

theorem ec96553_3747_1_5001 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2246 ec96553_3747_1_2379) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2246 ec96553_3747_1_2379 Bool.false Bool.false (ec96553_3747_1_5000 g T a)

theorem ec96553_3747_1_5002 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_1761 ec96553_3747_1_1822) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4823 g T a (ec96553_3747_1_4728 g T a)

theorem ec96553_3747_1_5005 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2350 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2245 ec96553_3747_1_2350) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2245 ec96553_3747_1_2350 Bool.false Bool.false (ec96553_3747_1_5002 g T a)

theorem ec96553_3747_1_5012 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2288 ec96553_3747_1_2332) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4893 g T a (ec96553_3747_1_4683 g T a)

theorem ec96553_3747_1_5016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2486 ec96553_3747_1_2501) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2486 ec96553_3747_1_2501 Bool.false Bool.false (ec96553_3747_1_5012 g T a)

theorem ec96553_3747_1_5039 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2152 ec96553_3747_1_2165) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4899 g T a (ec96553_3747_1_4848 g T a)

theorem ec96553_3747_1_5047 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2235 ec96553_3747_1_2233) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4948 g T a (ec96553_3747_1_4924 g T hT a)

theorem ec96553_3747_1_5049 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2230 ec96553_3747_1_2234) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_4947 g T a (ec96553_3747_1_4926 g T hT a)

theorem ec96553_3747_1_5056 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2231 ec96553_3747_1_2363) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_4934 g T a (ec96553_3747_1_4993 g T a)

theorem ec96553_3747_1_5066 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2245 ec96553_3747_1_2350) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_5005 g T a (ec96553_3747_1_4970 g T hT a)

theorem ec96553_3747_1_5068 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2486 ec96553_3747_1_2501) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5016 g T a (ec96553_3747_1_4962 g T a)

theorem ec96553_3747_1_5075 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2246 ec96553_3747_1_2379) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5001 g T a (ec96553_3747_1_5039 g T a)

theorem ec96553_3747_1_5076 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2414 ec96553_3747_1_2431) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_5022 g T a (ec96553_3747_1_5047 g T hT a)

theorem ec96553_3747_1_5077 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2413 ec96553_3747_1_2430) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_5023 g T a (ec96553_3747_1_5049 g T hT a)

theorem ec96553_3747_1_5080 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) ec96553_3747_1_2654 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2672 g T a) (Nat.add ec96553_3747_1_2592 ec96553_3747_1_2654) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2694 g T a ec96553_3747_1_2592 ec96553_3747_1_2654 Bool.false Bool.true (ec96553_3747_1_5077 g T hT a)

theorem ec96553_3747_1_5081 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) ec96553_3747_1_2655 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2674 g T a) (Nat.add ec96553_3747_1_2590 ec96553_3747_1_2655) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2714 g T a ec96553_3747_1_2590 ec96553_3747_1_2655 Bool.false Bool.true (ec96553_3747_1_5076 g T hT a)

theorem ec96553_3747_1_5088 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2406 ec96553_3747_1_2470) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_5059 g T a (ec96553_3747_1_5066 g T hT a)

theorem ec96553_3747_1_5089 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) ec96553_3747_1_2729 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_3747_1_2755 g T a) (Nat.add ec96553_3747_1_2612 ec96553_3747_1_2729) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_2761 g T a ec96553_3747_1_2612 ec96553_3747_1_2729 Bool.false Bool.true (ec96553_3747_1_5088 g T hT a)

theorem ec96553_3747_1_5151 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec96553_3747_1_224 g T) (ec96553_3747_1_5105 g T) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec96553_3747_1_762 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 3) (ec96553_3747_1_5140 g T a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec96553_3747_1_224 g T) (ec96553_3747_1_5105 g T)) ↦ ec96553_3747_1_836 g T (ec96553_3747_1_5140 g T a) (ec96553_3747_1_5146 g T hT) (ec96553_3747_1_3179 g T a (ec96553_3747_1_5141 g T a ec96553_3747_1_2800 ec96553_3747_1_2807 Bool.true Bool.true (ec96553_3747_1_5141 g T a ec96553_3747_1_2562 ec96553_3747_1_2716 Bool.true Bool.false (ec96553_3747_1_5141 g T a ec96553_3747_1_2227 ec96553_3747_1_2490 Bool.true Bool.false (ec96553_3747_1_5141 g T a ec96553_3747_1_1844 ec96553_3747_1_1662 Bool.true Bool.true (ec96553_3747_1_5132 g T a ec96553_3747_1_1830 Bool.true (nat_lit 7) (ec96553_3747_1_4684 g T a (ec96553_3747_1_5148 g T a h))) (ec96553_3747_1_4876 g T a)) (ec96553_3747_1_5075 g T a)) (ec96553_3747_1_5068 g T a)) (ec96553_3747_1_5089 g T hT a (ec96553_3747_1_5141 g T a ec96553_3747_1_2513 ec96553_3747_1_2520 Bool.true Bool.true (ec96553_3747_1_5008 g T a (ec96553_3747_1_4588 g T a (ec96553_3747_1_5132 g T a ec96553_3747_1_1839 Bool.true (nat_lit 524287) (ec96553_3747_1_4665 g T a (ec96553_3747_1_5149 g T hT a h))))) (ec96553_3747_1_5026 g T hT a (ec96553_3747_1_5141 g T a ec96553_3747_1_1948 ec96553_3747_1_2041 Bool.true Bool.false (ec96553_3747_1_4414 g T a h_1) (ec96553_3747_1_5132 g T a ec96553_3747_1_2036 Bool.false (nat_lit 524287) (ec96553_3747_1_4964 g T a (ec96553_3747_1_2945 g T a (ec96553_3747_1_4040 g T a (ec96553_3747_1_5145 g T a ec96553_3747_1_2792 ec96553_3747_1_2798 Bool.true Bool.true (ec96553_3747_1_5145 g T a ec96553_3747_1_2557 ec96553_3747_1_2629 Bool.true Bool.false (ec96553_3747_1_5145 g T a ec96553_3747_1_2214 ec96553_3747_1_2477 Bool.true Bool.false (ec96553_3747_1_5145 g T a ec96553_3747_1_1825 ec96553_3747_1_1637 Bool.true Bool.true (ec96553_3747_1_5133 g T a ec96553_3747_1_1806 Bool.true (nat_lit 1) (ec96553_3747_1_4451 g T a (ec96553_3747_1_5148 g T a h))) (ec96553_3747_1_4747 g T a)) (ec96553_3747_1_5056 g T a)) (ec96553_3747_1_5042 g T a)) (ec96553_3747_1_5081 g T hT a (ec96553_3747_1_5014 g T a (ec96553_3747_1_4984 g T hT a (ec96553_3747_1_5145 g T a ec96553_3747_1_1903 ec96553_3747_1_2014 Bool.true Bool.false (ec96553_3747_1_4163 g T a h_1) (ec96553_3747_1_5133 g T a ec96553_3747_1_2001 Bool.false (nat_lit 2097151) (ec96553_3747_1_4872 g T a (ec96553_3747_1_5150 g T hT a h h_1))))))))))))))))))

theorem ec96553_3747_1_5152 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec96553_3747_1_224 g T) (ec96553_3747_1_5105 g T) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_800 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec96553_3747_1_224 g T) (ec96553_3747_1_5105 g T)) ↦ ec96553_3747_1_3297 g T a (ec96553_3747_1_5054 g T a (ec96553_3747_1_4979 g T hT a (ec96553_3747_1_4718 g T a (ec96553_3747_1_4131 g T hT a (ec96553_3747_1_4000 g T hT a (ec96553_3747_1_2543 g T a ec96553_3747_1_1879 Bool.true (nat_lit 131071) (ec96553_3747_1_4371 g T a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 3) (ec96553_3747_1_5131 g T) (ec96553_3747_1_5140 g T a) (ec96553_3747_1_5146 g T hT) (ec96553_3747_1_3224 g T a (ec96553_3747_1_5142 g T a ec96553_3747_1_2794 ec96553_3747_1_2799 Bool.true Bool.true (ec96553_3747_1_5142 g T a ec96553_3747_1_2558 ec96553_3747_1_2630 Bool.true Bool.false (ec96553_3747_1_5142 g T a ec96553_3747_1_2213 ec96553_3747_1_2478 Bool.true Bool.false (ec96553_3747_1_5142 g T a ec96553_3747_1_1828 ec96553_3747_1_1638 Bool.true Bool.true (ec96553_3747_1_5136 g T a ec96553_3747_1_1811 Bool.true (nat_lit 7) (ec96553_3747_1_4453 g T a (ec96553_3747_1_5148 g T a h))) (ec96553_3747_1_4746 g T a)) (ec96553_3747_1_5057 g T a)) (ec96553_3747_1_5043 g T a)) (ec96553_3747_1_5079 g T hT a (ec96553_3747_1_5015 g T a (ec96553_3747_1_4986 g T hT a (ec96553_3747_1_5142 g T a ec96553_3747_1_1899 ec96553_3747_1_2013 Bool.true Bool.false (ec96553_3747_1_4162 g T a h_1) (ec96553_3747_1_5136 g T a ec96553_3747_1_1998 Bool.false (nat_lit 524287) (ec96553_3747_1_4873 g T a (ec96553_3747_1_5151 g T hT a h h_1)))))))))))))))))

theorem ec96553_3747_1_5153 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec96553_3747_1_224 g T) (ec96553_3747_1_5105 g T) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_5130 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec96553_3747_1_224 g T) (ec96553_3747_1_5105 g T)) ↦ ec96553_3747_1_200 (ec96553_3747_1_740 g T) ec96553_3747_1_569 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_5130 g T) (nat_lit 0) ec96553_3747_1_190 (ec96553_3747_1_828 g T) (ec96553_3747_1_2050 g T) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec96553_3747_1_831 g T ec96553_3747_1_287 ec96553_3747_1_446 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_3747_1_5129 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_5128 g T) (nat_lit 0) ec96553_3747_1_268 (ec96553_3747_1_829 g T) (ec96553_3747_1_1747 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec96553_3747_1_5128 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec96553_3747_1_5128 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec96553_3747_1_5139 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec96553_3747_1_5128 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_3747_1_384 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec96553_3747_1_5139 g T a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec96553_3747_1_5138 g T a).1 (ec96553_3747_1_369 g a)) (ec96553_3747_1_5152 g T hT a h h_1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_3747_1_5129 g T) (ec96553_3747_1_5128 g T) (ec96553_3747_1_219 g T) ec96553_3747_1_239 ec96553_3747_1_277 (ec96553_3747_1_1748 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_3747_1_5129 g T) (ec96553_3747_1_5130 g T) ec96553_3747_1_196 (nat_lit 2) (ec96553_3747_1_2051 g T)) (ec96553_3747_1_1096 g T)))

theorem ec96553_3747_1_5154 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) (h : Not (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T))) ↦ ec96553_3747_1_5103 g T hT fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec96553_3747_1_224 g T) (ec96553_3747_1_5105 g T)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a) (Nat.add ec96553_3747_1_2802 ec96553_3747_1_2812) (ec96553_3747_1_5134 g T a ec96553_3747_1_2802 ec96553_3747_1_2812 Bool.true Bool.false (ec96553_3747_1_5134 g T a ec96553_3747_1_2582 ec96553_3747_1_2720 Bool.true Bool.false (ec96553_3747_1_5134 g T a ec96553_3747_1_2346 ec96553_3747_1_2453 Bool.true Bool.false (ec96553_3747_1_5134 g T a ec96553_3747_1_1862 ec96553_3747_1_2202 Bool.true Bool.true (ec96553_3747_1_5137 g T a ec96553_3747_1_1842 Bool.true (nat_lit 63) (ec96553_3747_1_4814 g T a (ec96553_3747_1_5149 g T hT a h))) (ec96553_3747_1_4888 g T a)) (ec96553_3747_1_5071 g T a)) (ec96553_3747_1_5085 g T a)) (ec96553_3747_1_5091 g T hT a (ec96553_3747_1_5134 g T a ec96553_3747_1_2521 ec96553_3747_1_2563 Bool.false Bool.false (ec96553_3747_1_5050 g T hT a (ec96553_3747_1_4673 g T a (ec96553_3747_1_5137 g T a ec96553_3747_1_2057 Bool.false (nat_lit 63) (ec96553_3747_1_4997 g T a (ec96553_3747_1_2946 g T a (ec96553_3747_1_4398 g T a (ec96553_3747_1_5143 g T a ec96553_3747_1_2793 ec96553_3747_1_2797 Bool.true Bool.true (ec96553_3747_1_5143 g T a ec96553_3747_1_2559 ec96553_3747_1_2628 Bool.true Bool.false (ec96553_3747_1_5143 g T a ec96553_3747_1_2212 ec96553_3747_1_2476 Bool.true Bool.false (ec96553_3747_1_5143 g T a ec96553_3747_1_1827 ec96553_3747_1_1639 Bool.true Bool.true (ec96553_3747_1_5147 g T a ec96553_3747_1_1812 Bool.true (nat_lit 1) (ec96553_3747_1_4452 g T a (ec96553_3747_1_5148 g T a h))) (ec96553_3747_1_4748 g T a)) (ec96553_3747_1_5058 g T a)) (ec96553_3747_1_5041 g T a)) (ec96553_3747_1_5080 g T hT a (ec96553_3747_1_5013 g T a (ec96553_3747_1_4985 g T hT a (ec96553_3747_1_5143 g T a ec96553_3747_1_1901 ec96553_3747_1_2015 Bool.true Bool.false (ec96553_3747_1_4164 g T a h_1) (ec96553_3747_1_5147 g T a ec96553_3747_1_1999 Bool.false (nat_lit 524287) (ec96553_3747_1_4874 g T a (ec96553_3747_1_5150 g T hT a h h_1)))))))))))))) (ec96553_3747_1_5134 g T a ec96553_3747_1_2419 ec96553_3747_1_2392 Bool.false Bool.false (ec96553_3747_1_5134 g T a ec96553_3747_1_2158 ec96553_3747_1_2265 Bool.false Bool.false (ec96553_3747_1_5137 g T a ec96553_3747_1_2154 Bool.false (nat_lit 63) (ec96553_3747_1_4950 g T a (ec96553_3747_1_146 (ec96553_3747_1_997 g T a) (ec96553_3747_1_5139 g T a) (ec96553_3747_1_2830 g T a) (ec96553_3747_1_3535 g T a (ec96553_3747_1_5070 g T a (ec96553_3747_1_5036 g T hT a (ec96553_3747_1_4835 g T a (ec96553_3747_1_4275 g T hT a (ec96553_3747_1_4229 g T hT a (ec96553_3747_1_2570 g T a ec96553_3747_1_1902 Bool.false (nat_lit 131071) (ec96553_3747_1_4503 g T a (ec96553_3747_1_5151 g T hT a h h_1)))))))))))) (ec96553_3747_1_5137 g T a ec96553_3747_1_2263 Bool.false (nat_lit 63) (ec96553_3747_1_4536 g T a ((ec96553_3747_1_5138 g T a).2.2.2.2.1 (ec96553_3747_1_5152 g T hT a h h_1))))) (ec96553_3747_1_5134 g T a ec96553_3747_1_2011 ec96553_3747_1_2262 Bool.false Bool.false (ec96553_3747_1_5137 g T a ec96553_3747_1_1996 Bool.false (nat_lit 63) (ec96553_3747_1_4513 g T a (ec96553_3747_1_1224 g T (ec96553_3747_1_5153 g T hT a h h_1)))) (ec96553_3747_1_5137 g T a ec96553_3747_1_2261 Bool.false (nat_lit 63) (ec96553_3747_1_4574 g T a ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec96553_3747_1_5128 g T) (ec96553_3747_1_5130 g T) Bool.false (nat_lit 2) (nat_lit 1) (ec96553_3747_1_575 g T) (@Eq.refl.{1} Bool Bool.true)).1 (ec96553_3747_1_5153 g T hT a h h_1))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_3747_1_5155 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1331 g T)) (ec96553_3747_1_5154 g T hT a)

theorem ec96553_3747_1_5156 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec96553_3747_1_1546 g T a) (ec96553_3747_1_759 g T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec96553_3747_1_888 g T a) (ec96553_3747_1_1191 g T a)) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec96553_3747_1_1546 g T a) (ec96553_3747_1_888 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @Mathlib.Tactic.LinearCombination.le_of_le.{0} Real (ec96553_3747_1_1191 g T a) (ec96553_3747_1_1546 g T a) (ec96553_3747_1_759 g T) (ec96553_3747_1_888 g T a) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedCancelAddMonoid (ec96553_3747_1_5155 g T hT a)

theorem ec96553_3747_1_5157 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec96553_3747_1_1546 g T a) (ec96553_3747_1_888 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_3747_1_5156 g T hT a (ec96553_3747_1_4205 g T a)

theorem ec96553_3747_1_5158 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_3747_1_1593 g T a) (ec96553_3747_1_888 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ (by (try delta Real.instPreorder AddSemigroup.toAdd AddMonoid.toAddSemigroup AddMonoidWithOne.toAddMonoid Distrib.toAdd instDistribOfSemiring OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.K); exact (ec96553_3747_1_5157 g T hT a))

theorem ec96553_3747_1_5159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_3747_1_1553 g T a) (ec96553_3747_1_888 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @le_trans.{0} Real Real.instPreorder (ec96553_3747_1_1553 g T a) (ec96553_3747_1_1593 g T a) (ec96553_3747_1_888 g T a) (@add_le_add.{0} Real ec96553_3747_1_313 Real.instPreorder ec96553_3747_1_122 (@IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec96553_3747_1_1279 g T a) (ec96553_3747_1_1361 g T a) (ec96553_3747_1_339 g T) (ec96553_3747_1_339 g T) (@LT.lt.le.{0} Real (@PartialOrder.toPreorder.{0} Real ec96553_3747_1_275) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec96553_3747_1_168) (ec96553_3747_1_36 ec96553_3747_1_275 ec96553_3747_1_121 (ec96553_3747_1_1019 g T a))) (ec96553_3747_1_1361 g T a) (@Nat.ceil_lt_add_one.{0} Real Real.semiring Real.linearOrder ec96553_3747_1_121 (ec96553_3747_1_1019 g T a) Real.instIsStrictOrderedRing (@add_nonneg.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid) ec96553_3747_1_18 ec96553_3747_1_122 (ec96553_3747_1_425 g T a) (ec96553_3747_1_685 g T a) (@ec96553_3747_1_111 (ec96553_3747_1_201 g a) (ec96553_3747_1_86 T) ec96553_3747_1_18 ec96553_3747_1_107 (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.K_nn (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) a) (@ec96553_3747_1_302 (ec96553_3747_1_86 T) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec96553_3747_1_18) (ec96553_3747_1_45 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real ec96553_3747_1_181))))) (ec96553_3747_1_283 T)) (@LT.lt.{0} Nat instLTNat ec96553_3747_1_123 T) (@Nat.cast_pos'.{0} Real ec96553_3747_1_132 Real.partialOrder ec96553_3747_1_122 Real.instZeroLEOneClass (@NeZero.charZero_one.{0} Real ec96553_3747_1_132 ec96553_3747_1_318) T) hT))) (@ec96553_3747_1_111 (ec96553_3747_1_475 g T) (ec96553_3747_1_384 g a) ec96553_3747_1_18 ec96553_3747_1_107 (@ec96553_3747_1_111 ec96553_3747_1_215 (ec96553_3747_1_159 g T) ec96553_3747_1_18 ec96553_3747_1_107 (@ec96553_3747_1_302 ec96553_3747_1_215 (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec96553_3747_1_215 (nat_lit 2) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial ec96553_3747_1_588 (@Eq.refl.{1} Bool (Nat.ble ec96553_3747_1_138 (nat_lit 2))))) (ec96553_3747_1_370 (ec96553_3747_1_31 g T))) (ec96553_3747_1_370 (ec96553_3747_1_340 g a)))))) (@le_rfl.{0} Real Real.instPreorder (ec96553_3747_1_339 g T))) (ec96553_3747_1_5158 g T hT a)

theorem ec96553_3747_1_5160 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real Real.instLE (ec96553_3747_1_57 (ec96553_3747_1_1290 g T a)) (ec96553_3747_1_888 g T a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec96553_3747_1_57 (ec96553_3747_1_1290 g T a)) (ec96553_3747_1_888 g T a)) (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1553 g T a) (ec96553_3747_1_888 g T a)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec96553_3747_1_57 (ec96553_3747_1_1290 g T a)) (ec96553_3747_1_888 g T a)) (@LE.le.{0} Real Real.instLE (ec96553_3747_1_1553 g T a) (ec96553_3747_1_888 g T a))) (@ec96553_3747_1_8 (ec96553_3747_1_231 (ec96553_3747_1_1290 g T a)) (ec96553_3747_1_1553 g T a) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec96553_3747_1_888 g T a)) (@Nat.cast_add.{0} Real ec96553_3747_1_132 (ec96553_3747_1_1154 g T a) (ec96553_3747_1_31 g T)))) (ec96553_3747_1_5159 g T hT a)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Row degree cutoffs. The cost beyond the main rate is bounded by
half the margin. -/
lemma L_le (hT : 0 < T) (a : Bool) :
    (g.plan.L T (g.depth T) a : ℝ) ≤ (g.rate a + g.margin / 2) * g.K * T := by
  exact (@Eq.mpr (@LE.le Real Real.instLE (ec96553_3747_1_57 (ec96553_3747_1_310 g T a)) (ec96553_3747_1_888 g T a)) (@LE.le Real Real.instLE (ec96553_3747_1_57 (ec96553_3747_1_1290 g T a)) (ec96553_3747_1_888 g T a)) (@id (@Eq Prop (@LE.le Real Real.instLE (ec96553_3747_1_57 (ec96553_3747_1_310 g T a)) (ec96553_3747_1_888 g T a)) (@LE.le Real Real.instLE (ec96553_3747_1_57 (ec96553_3747_1_1290 g T a)) (ec96553_3747_1_888 g T a))) (@congrArg Nat Prop (ec96553_3747_1_310 g T a) (ec96553_3747_1_1290 g T a) (fun (_a : Nat) ↦ @LE.le Real Real.instLE (ec96553_3747_1_57 _a) (ec96553_3747_1_888 g T a)) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L.eq_1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) T (ec96553_3747_1_31 g T) a))) (ec96553_3747_1_5160 g T hT a))

@[reducible] noncomputable def ec96553_4398_1_389 :
    Nat :=
  Nat.add ec96553_4398_1_155 ec96553_4398_1_171

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec73979_3284_1_1070 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_964 g p

theorem ec73979_3284_1_1073 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_983 g p

theorem ec73979_3284_1_1074 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_948 g p

theorem ec73979_3284_1_1075 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_933 g T

theorem ec73979_3284_1_1077 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_941 g p

theorem ec73979_3284_1_1080 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_966 g p

theorem ec73979_3284_1_1082 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_967 g p

theorem ec73979_3284_1_1083 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_937 g p

theorem ec73979_3284_1_1084 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_955 g p

theorem ec73979_3284_1_1086 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) (ec73979_3284_1_510 g p) ec73979_3284_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_979 g p

theorem ec73979_3284_1_1099 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_957 g p

theorem ec73979_3284_1_1102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_956 g p

theorem ec73979_3284_1_1107 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_976 g p

theorem ec73979_3284_1_1127 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1017 g T p

theorem ec73979_3284_1_1133 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_985 g T p

theorem ec73979_3284_1_1134 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), p_1 w → @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_989 g p hp

theorem ec73979_3284_1_1136 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_999 g T p

theorem ec73979_3284_1_1139 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1028 g T p

theorem ec73979_3284_1_1140 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1023 g p hp

theorem ec73979_3284_1_1144 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d e : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → @LE.le.{0} Real Real.instLE d e → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w e f :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1037 g p hp

theorem ec73979_3284_1_1159 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → ∀ (n : Nat), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) d) (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)))))) f n) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1040 g p hp

theorem ec73979_3284_1_1161 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1039 g T p

theorem ec73979_3284_1_1170 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1013 g T p

theorem ec73979_3284_1_1172 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1019 g T p

theorem ec73979_3284_1_1201 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1074 g p

theorem ec73979_3284_1_1213 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1107 g p

theorem ec73979_3284_1_1215 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1075 g T

theorem ec73979_3284_1_1223 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1084 g p

theorem ec73979_3284_1_1224 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1082 g p

theorem ec73979_3284_1_1225 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1083 g p

theorem ec73979_3284_1_1226 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1102 g p

theorem ec73979_3284_1_1228 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1073 g p

theorem ec73979_3284_1_1230 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1080 g p

theorem ec73979_3284_1_1232 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1077 g p

theorem ec73979_3284_1_1243 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) (ec73979_3284_1_510 g p) ec73979_3284_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1086 g p

theorem ec73979_3284_1_1247 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1099 g p

theorem ec73979_3284_1_1248 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1070 g p

theorem ec73979_3284_1_1250 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), p_1 w → @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1134 g p hp

theorem ec73979_3284_1_1257 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1127 g T p

theorem ec73979_3284_1_1260 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1133 g T p

theorem ec73979_3284_1_1263 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1161 g T p

theorem ec73979_3284_1_1280 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1136 g T p

theorem ec73979_3284_1_1281 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1140 g p hp

theorem ec73979_3284_1_1285 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1170 g T p

theorem ec73979_3284_1_1295 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → ∀ (n : Nat), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) d) (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)))))) f n) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1159 g p hp

theorem ec73979_3284_1_1300 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1172 g T p

theorem ec73979_3284_1_1302 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1139 g T p

theorem ec73979_3284_1_1303 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d e : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → @LE.le.{0} Real Real.instLE d e → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w e f :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1144 g p hp

theorem ec73979_3284_1_1332 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_586 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_586 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1213 g p

theorem ec73979_3284_1_1333 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_322 g)) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_567 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1224 g p

theorem ec73979_3284_1_1334 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (ec73979_3284_1_510 g p) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_547 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1201 g p

theorem ec73979_3284_1_1337 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_570 g p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1223 g p

theorem ec73979_3284_1_1341 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_401 g T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_401 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_3284_1_1215 g T

theorem ec73979_3284_1_1346 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec73979_3284_1_91)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec73979_3284_1_91))) (ec73979_3284_1_510 g p) ec73979_3284_1_214) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1243 g p

theorem ec73979_3284_1_1350 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_510 g p) ec73979_3284_1_165) ec73979_3284_1_167) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1226 g p

theorem ec73979_3284_1_1352 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), ec73979_3284_1_579 g p (ec73979_3284_1_551 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1225 g p

theorem ec73979_3284_1_1357 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_577 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_577 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1230 g p

theorem ec73979_3284_1_1365 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_597 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_597 g p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1247 g p

theorem ec73979_3284_1_1366 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) (ec73979_3284_1_551 g p) → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_551 g p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1232 g p

theorem ec73979_3284_1_1374 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (ec73979_3284_1_547 g p)) (ec73979_3284_1_547 g p) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec73979_3284_1_167 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1248 g p

theorem ec73979_3284_1_1377 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) ec73979_3284_1_167) (ec73979_3284_1_547 g p)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_3284_1_165) (ec73979_3284_1_547 g p)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) ↦ ec73979_3284_1_1228 g p

theorem ec73979_3284_1_1383 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_600 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_600 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1302 g T p

theorem ec73979_3284_1_1384 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_585 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_585 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1285 g T p

theorem ec73979_3284_1_1387 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {a₁ a₂ : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)} (f : @ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp) → Prop), @Eq.{1} (@ec73979_3284_1_642 g p (ec73979_3284_1_718 p hp)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1281 g p hp

theorem ec73979_3284_1_1389 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → ∀ (n : Nat), @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n) d) (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)) (@AddMonoidAlgebra.semiring.{0, 0} (ZMod p) (@Finsupp.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} (ZMod p) (ec73979_3284_1_718 p hp)) (@Finsupp.instAddMonoid.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) Nat Nat.instAddMonoid)))))) f n) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1295 g p hp

theorem ec73979_3284_1_1392 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_599 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_599 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1257 g T p

theorem ec73979_3284_1_1398 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec73979_3284_1_589 g T p)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1263 g T p

theorem ec73979_3284_1_1404 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_598 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_598 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1260 g T p

theorem ec73979_3284_1_1406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_160 T) (ec73979_3284_1_511 g p)) (ec73979_3284_1_589 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1300 g T p

theorem ec73979_3284_1_1422 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {d e : Real} {w : Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real} {f : @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp)}, @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w d f → @LE.le.{0} Real Real.instLE d e → @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) (ZMod p) (ec73979_3284_1_718 p hp) w e f :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1303 g p hp

theorem ec73979_3284_1_1423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) {p_1 : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp) → Prop} (w : @ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)), p_1 w → @Exists.{1} (@ec73979_3284_1_657 g p (ec73979_3284_1_718 p hp)) p_1 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (p : Nat) (hp : Fact (Nat.Prime p)) ↦ @ec73979_3284_1_1250 g p hp

theorem ec73979_3284_1_1426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec73979_3284_1_608 g T p) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec73979_3284_1_608 g T p) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T p : Nat) ↦ ec73979_3284_1_1280 g T p

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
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

lemma row_bound (hT : 0 < T)
    {z : g.σ → ℤ} {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r)
    (a : Bool) {A : ℝ} (hA : ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K) (b : g.Row T) :
    ∑ c, ‖g.full T z a b c‖ ≤
      exp (T * g.R + ((A + g.rate a + g.margin / 2) * g.K * T) * r) := by
  obtain ⟨a', i⟩ := b
  simp only [full, Plan.S, Matrix.of_apply]
  by_cases ha : a' = a
  swap
  · simp only [ite_eq_right ha, norm_zero, Finset.sum_const_zero]
    exact (Real.exp_pos _).le
  subst a'
  simp only [↓reduceIte]
  let t := T - 2 * g.depth T
  have ht : t ≤ T := Nat.sub_le ..
  refine (column_norm ..).trans ((norm_translate_le hr hz _).trans ?_)
  rw [Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hr))
    (Real.exp_pos _).le (Real.exp_pos _).le
  · refine (norm_mul_le ..).trans ?_
    rw [norm_monomial, norm_one, mul_one, Real.exp_nat_mul]
    exact (norm_pow_le _ t).trans ((pow_le_pow_left₀ (norm_nonneg _) (g.q_norm a) t).trans
      (pow_le_pow_right₀ (Real.one_le_exp g.R_nn) ht))
  · refine (Nat.cast_le.mpr ((totalDegree_mul ..).trans (add_le_add
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_right _ ht))
      ((totalDegree_monomial_le ..).trans i.le)))).trans ?_
    rw [Nat.cast_add, Nat.cast_mul]
    linear_combination (T : ℝ) * hA + g.L_le T hT a

@[reducible] noncomputable def ec24948_3334_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_127

@[reducible] noncomputable def ec24948_3334_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_125

@[reducible] noncomputable def ec24948_3334_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_125

@[reducible] noncomputable def ec24948_3334_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_127

theorem ec24948_3334_1_166 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_3334_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_3334_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_3334_1_127 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec24948_3334_1_127

@[reducible] noncomputable def ec24948_3334_1_167 :
    Nat :=
  ec24948_3334_1_146 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_179 :
    Nat :=
  ec24948_3334_1_147 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_180 :
    Nat :=
  ec24948_3334_1_155 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_183 :
    Nat :=
  ec24948_3334_1_150 (nat_lit 1)

theorem ec24948_3334_1_187 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_3334_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_3334_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_3334_1_127 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec24948_3334_1_127

theorem ec24948_3334_1_188 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_3334_1_127), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_3334_1_127 s ec24948_3334_1_127 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec24948_3334_1_127

theorem ec24948_3334_1_190 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec24948_3334_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_3334_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_3334_1_127 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec24948_3334_1_127

@[reducible] noncomputable def ec24948_3334_1_196 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_175

@[reducible] noncomputable def ec24948_3334_1_218 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_175

@[reducible] noncomputable def ec24948_3334_1_226 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_3334_1_180

@[reducible] noncomputable def ec24948_3334_1_227 :
    Nat :=
  ec24948_3334_1_147 ec24948_3334_1_74

@[reducible] noncomputable def ec24948_3334_1_244 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_3334_1_167

theorem ec24948_3334_1_245 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_3334_1_175) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_3334_1_175 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_3334_1_175 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1076) ec24948_3334_1_175 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec24948_3334_1_175 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec24948_3334_1_175

@[reducible] noncomputable def ec24948_3334_1_253 :
    Nat :=
  ec24948_3334_1_155 ec24948_3334_1_33

@[reducible] noncomputable def ec24948_3334_1_259 :
    Nat :=
  ec24948_3334_1_218 (nat_lit 1)

theorem ec24948_3334_1_260 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_3334_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_3334_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_3334_1_175 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec24948_3334_1_175

@[reducible] noncomputable def ec24948_3334_1_274 :
    Nat :=
  ec24948_3334_1_196 (nat_lit 1)

theorem ec24948_3334_1_275 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) ec24948_3334_1_175), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec24948_3334_1_175 s ec24948_3334_1_175 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec24948_3334_1_175

@[reducible] noncomputable def ec24948_3334_1_280 :
    Nat :=
  ec24948_3334_1_146 ec24948_3334_1_33

@[reducible] noncomputable def ec24948_3334_1_289 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_231

@[reducible] noncomputable def ec24948_3334_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_235

@[reducible] noncomputable def ec24948_3334_1_296 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_235

@[reducible] noncomputable def ec24948_3334_1_297 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_231

@[reducible] noncomputable def ec24948_3334_1_300 :
    Nat :=
  ec24948_3334_1_289 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_309 :
    Nat :=
  ec24948_3334_1_196 ec24948_3334_1_52

@[reducible] noncomputable def ec24948_3334_1_316 :
    Nat :=
  ec24948_3334_1_218 ec24948_3334_1_52

@[reducible] noncomputable def ec24948_3334_1_325 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_3334_1_274

@[reducible] noncomputable def ec24948_3334_1_334 :
    Nat :=
  ec24948_3334_1_294 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_343 :
    Nat :=
  ec24948_3334_1_296 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_346 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_3334_1_259

@[reducible] noncomputable def ec24948_3334_1_365 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec24948_3334_1_226

@[reducible] noncomputable def ec24948_3334_1_367 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999998)) ec24948_3334_1_226

@[reducible] noncomputable def ec24948_3334_1_368 :
    Nat → Nat :=
  Nat.add ec24948_3334_1_316

@[reducible] noncomputable def ec24948_3334_1_371 :
    Nat → Nat :=
  Nat.add ec24948_3334_1_346

@[reducible] noncomputable def ec24948_3334_1_375 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_309

@[reducible] noncomputable def ec24948_3334_1_384 :
    Nat :=
  Nat.mul (nat_lit 159873) ec24948_3334_1_343

@[reducible] noncomputable def ec24948_3334_1_394 :
    Nat :=
  ec24948_3334_1_289 ec24948_3334_1_1

@[reducible] noncomputable def ec24948_3334_1_396 :
    Nat :=
  ec24948_3334_1_218 ec24948_3334_1_116

@[reducible] noncomputable def ec24948_3334_1_398 :
    Nat :=
  ec24948_3334_1_196 ec24948_3334_1_116

@[reducible] noncomputable def ec24948_3334_1_410 :
    Nat :=
  Nat.mul (nat_lit 7) ec24948_3334_1_334

@[reducible] noncomputable def ec24948_3334_1_413 :
    Nat :=
  Nat.mul (nat_lit 69) ec24948_3334_1_300

@[reducible] noncomputable def ec24948_3334_1_422 :
    Nat :=
  ec24948_3334_1_296 ec24948_3334_1_133

@[reducible] noncomputable def ec24948_3334_1_423 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_398

@[reducible] noncomputable def ec24948_3334_1_436 :
    Nat :=
  ec24948_3334_1_297 ec24948_3334_1_111

@[reducible] noncomputable def ec24948_3334_1_462 :
    Nat :=
  Nat.mul (nat_lit 10) ec24948_3334_1_422

@[reducible] noncomputable def ec24948_3334_1_471 :
    Nat :=
  ec24948_3334_1_296 ec24948_3334_1_177

@[reducible] noncomputable def ec24948_3334_1_475 :
    Nat :=
  ec24948_3334_1_297 ec24948_3334_1_162

@[reducible] noncomputable def ec24948_3334_1_476 :
    Nat :=
  ec24948_3334_1_289 ec24948_3334_1_162

@[reducible] noncomputable def ec24948_3334_1_500 :
    Nat :=
  Nat.add ec24948_3334_1_244 ec24948_3334_1_253

@[reducible] noncomputable def ec24948_3334_1_501 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_476

@[reducible] noncomputable def ec24948_3334_1_503 :
    Nat :=
  Nat.mul (nat_lit 6400) ec24948_3334_1_471

@[reducible] noncomputable def ec24948_3334_1_548 :
    Nat :=
  ec24948_3334_1_368 ec24948_3334_1_398

@[reducible] noncomputable def ec24948_3334_1_564 :
    Nat :=
  ec24948_3334_1_371 ec24948_3334_1_375

@[reducible] noncomputable def ec24948_3334_1_569 :
    Nat :=
  ec24948_3334_1_368 ec24948_3334_1_396

@[reducible] noncomputable def ec24948_3334_1_580 :
    Nat :=
  ec24948_3334_1_371 ec24948_3334_1_423

@[reducible] noncomputable def ec24948_3334_1_590 :
    Nat :=
  ec24948_3334_1_7 ec24948_3334_1_548

@[reducible] noncomputable def ec24948_3334_1_593 :
    Nat :=
  ec24948_3334_1_7 ec24948_3334_1_569

@[reducible] noncomputable def ec24948_3334_1_625 :
    Nat :=
  Nat.add ec24948_3334_1_462 ec24948_3334_1_410

@[reducible] noncomputable def ec24948_3334_1_634 :
    Nat :=
  Nat.add ec24948_3334_1_436 ec24948_3334_1_475

@[reducible] noncomputable def ec24948_3334_1_635 :
    Nat :=
  Nat.add ec24948_3334_1_503 ec24948_3334_1_384

@[reducible] noncomputable def ec24948_3334_1_637 :
    Nat :=
  Nat.add ec24948_3334_1_501 ec24948_3334_1_413

@[reducible] noncomputable def ec24948_3334_1_651 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 223999)) ec24948_3334_1_625

@[reducible] noncomputable def ec24948_3334_1_672 :
    Nat :=
  ec24948_3334_1_71 ec24948_3334_1_637

@[reducible] noncomputable def ec24948_3334_1_676 :
    Nat :=
  ec24948_3334_1_17 ec24948_3334_1_635

@[reducible] noncomputable def ec24948_3334_1_775 :
    Nat :=
  Nat.add ec24948_3334_1_394 ec24948_3334_1_634

@[reducible] noncomputable def ec24948_3334_1_792 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec24948_3334_1_775

@[reducible] noncomputable def ec24948_3334_1_1008 :
    Nat :=
  Nat.add ec24948_3334_1_676 ec24948_3334_1_651

@[reducible] noncomputable def ec24948_3334_1_1106 :
    Nat :=
  Nat.add ec24948_3334_1_672 ec24948_3334_1_792

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

@[reducible] noncomputable def ec4053_686_1_191 :
    Nat :=
  ec4053_686_1_113 ec4053_686_1_11

@[reducible] noncomputable def ec4053_686_1_247 :
    Nat :=
  Nat.mul (nat_lit 64) ec4053_686_1_191

theorem ec4053_686_1_250 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec4053_686_1_64)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec4053_686_1_64 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec4053_686_1_221 g).2.1

@[reducible] noncomputable def ec4053_686_1_319 :
    Nat :=
  ec4053_686_1_213 ec4053_686_1_247

@[reducible] noncomputable def ec4053_686_1_320 :
    Nat :=
  Nat.add ec4053_686_1_239 ec4053_686_1_191

@[reducible] noncomputable def ec4053_686_1_336 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_320

theorem ec4053_686_1_624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_686_1_81) (ec4053_686_1_426 g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec4053_686_1_426 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_686_1_81 (ec4053_686_1_426 g) (ec4053_686_1_426 g) (ec4053_686_1_431 g)

theorem ec4053_686_1_628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g) ec4053_686_1_66 (ec4053_686_1_290 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_475 g ec4053_686_1_66 (ec4053_686_1_299 g) (ec4053_686_1_290 g) (ec4053_686_1_469 g)

theorem ec4053_686_1_650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec4053_686_1_92 (ec4053_686_1_423 g) ec4053_686_1_9 ec4053_686_1_175 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_475 g ec4053_686_1_9 (ec4053_686_1_39 g) ec4053_686_1_175 (ec4053_686_1_628 g)

theorem ec4053_686_1_723 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4053_686_1_369) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec4053_686_1_369 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec4053_686_1_721

theorem ec4053_686_1_725 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.CK_order g) (ec4053_686_1_722 g)

theorem ec4053_686_1_740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_465 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_359) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_359 (ec4053_686_1_465 g T) (ec4053_686_1_691 g T) (ec4053_686_1_736 g T)

theorem ec4053_686_1_745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_39 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_355) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_355 (ec4053_686_1_39 g) (ec4053_686_1_690 g T) (ec4053_686_1_741 g T)

theorem ec4053_686_1_747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_39 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_355) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_355 (ec4053_686_1_39 g) (ec4053_686_1_690 g T) (ec4053_686_1_741 g T)

theorem ec4053_686_1_748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec4053_686_1_39 g))) (Nat.mul (nat_lit 100) ec4053_686_1_534) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_710 g T (ec4053_686_1_39 g) ec4053_686_1_534 (nat_lit 100) (ec4053_686_1_747 g T)

theorem ec4053_686_1_749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4053_686_1_39 g)) (Nat.mul (nat_lit 2) ec4053_686_1_533) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_716 g T (ec4053_686_1_39 g) ec4053_686_1_533 (nat_lit 2) (ec4053_686_1_745 g T)

theorem ec4053_686_1_750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_299 g) (ec4053_686_1_73 T)) (Nat.add ec4053_686_1_549 ec4053_686_1_544) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_711 g T (ec4053_686_1_299 g) (ec4053_686_1_73 T) ec4053_686_1_549 ec4053_686_1_544 (ec4053_686_1_706 g T ec4053_686_1_399 (ec4053_686_1_299 g) (ec4053_686_1_700 g T) (ec4053_686_1_732 g T)) (ec4053_686_1_706 g T ec4053_686_1_375 (ec4053_686_1_73 T) (ec4053_686_1_697 g T) (ec4053_686_1_734 g T))

theorem ec4053_686_1_752 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_298 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_338) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_338 (ec4053_686_1_298 g) (ec4053_686_1_686 g T) (ec4053_686_1_746 g T)

theorem ec4053_686_1_753 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_298 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_338) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_338 (ec4053_686_1_298 g) (ec4053_686_1_686 g T) (ec4053_686_1_746 g T)

theorem ec4053_686_1_755 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_298 g) ec4053_686_1_525 → @Eq.{1} Real (ec4053_686_1_298 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec4053_686_1_39 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_538 ec4053_686_1_525) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec4053_686_1_39 g)) (ec4053_686_1_298 g) ec4053_686_1_538 ec4053_686_1_525 (ec4053_686_1_748 g T)

theorem ec4053_686_1_756 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_33 g) ec4053_686_1_541 → @LE.le.{0} Real Real.instLE (ec4053_686_1_298 g) (ec4053_686_1_33 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_529 ec4053_686_1_541) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_715 g T (ec4053_686_1_298 g) (ec4053_686_1_33 g) ec4053_686_1_529 ec4053_686_1_541 (ec4053_686_1_753 g T)

theorem ec4053_686_1_757 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_34 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_328) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_328 (ec4053_686_1_34 g) (ec4053_686_1_680 g T) (ec4053_686_1_751 g T)

theorem ec4053_686_1_759 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_34 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_328) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_328 (ec4053_686_1_34 g) (ec4053_686_1_680 g T) (ec4053_686_1_751 g T)

theorem ec4053_686_1_763 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec4053_686_1_34 g)) (Nat.mul (nat_lit 4) ec4053_686_1_513) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_716 g T (ec4053_686_1_34 g) ec4053_686_1_513 (nat_lit 4) (ec4053_686_1_759 g T)

theorem ec4053_686_1_764 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_39 g) ec4053_686_1_533 → @LE.le.{0} Real Real.instLE (ec4053_686_1_34 g) (ec4053_686_1_39 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_514 ec4053_686_1_533) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_715 g T (ec4053_686_1_34 g) (ec4053_686_1_39 g) ec4053_686_1_514 ec4053_686_1_533 (ec4053_686_1_757 g T)

theorem ec4053_686_1_765 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_300 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_321) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_321 (ec4053_686_1_300 g) (ec4053_686_1_678 g T) (ec4053_686_1_758 g T)

theorem ec4053_686_1_766 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_300 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_321) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_321 (ec4053_686_1_300 g) (ec4053_686_1_678 g T) (ec4053_686_1_758 g T)

theorem ec4053_686_1_768 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec4053_686_1_34 g)) ec4053_686_1_526 → @Eq.{1} Real (ec4053_686_1_300 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec4053_686_1_34 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_512 ec4053_686_1_526) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_717 g T (ec4053_686_1_300 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec4053_686_1_34 g)) ec4053_686_1_512 ec4053_686_1_526 (ec4053_686_1_765 g T)

theorem ec4053_686_1_769 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_686_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_311) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_311 ec4053_686_1_30 (ec4053_686_1_673 g T) (ec4053_686_1_767 g T)

theorem ec4053_686_1_771 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) ec4053_686_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_311) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_311 ec4053_686_1_30 (ec4053_686_1_673 g T) (ec4053_686_1_767 g T)

theorem ec4053_686_1_773 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_73 T) (ec4053_686_1_33 g))) (Nat.add ec4053_686_1_543 ec4053_686_1_542) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_718 g T (ec4053_686_1_73 T) (ec4053_686_1_33 g) ec4053_686_1_543 ec4053_686_1_542 (ec4053_686_1_704 g T ec4053_686_1_375 (ec4053_686_1_73 T) (ec4053_686_1_697 g T) (ec4053_686_1_734 g T)) (ec4053_686_1_704 g T ec4053_686_1_368 (ec4053_686_1_33 g) (ec4053_686_1_695 g T) (ec4053_686_1_735 g T))

theorem ec4053_686_1_775 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4053_686_1_30)) (Nat.mul (nat_lit 10) ec4053_686_1_506) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_710 g T ec4053_686_1_30 ec4053_686_1_506 (nat_lit 10) (ec4053_686_1_769 g T)

theorem ec4053_686_1_776 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4053_686_1_30) (Nat.mul (nat_lit 256) ec4053_686_1_504) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_716 g T ec4053_686_1_30 ec4053_686_1_504 (nat_lit 256) (ec4053_686_1_771 g T)

theorem ec4053_686_1_777 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_299 g) (ec4053_686_1_78 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_550 ec4053_686_1_539) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_717 g T (ec4053_686_1_299 g) (ec4053_686_1_78 g) ec4053_686_1_550 ec4053_686_1_539 (ec4053_686_1_704 g T ec4053_686_1_399 (ec4053_686_1_299 g) (ec4053_686_1_700 g T) (ec4053_686_1_732 g T)) (ec4053_686_1_749 g T)

theorem ec4053_686_1_778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_550 ec4053_686_1_539) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_777 g T (ec4053_686_1_250 g)

theorem ec4053_686_1_780 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_686_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_295) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_295 ec4053_686_1_28 (ec4053_686_1_669 g T) (ec4053_686_1_770 g T)

theorem ec4053_686_1_781 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) ec4053_686_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_295) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_295 ec4053_686_1_28 (ec4053_686_1_669 g T) (ec4053_686_1_770 g T)

theorem ec4053_686_1_785 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_265 g T) ec4053_686_1_467 → @Eq.{1} Real (ec4053_686_1_265 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_73 T) (ec4053_686_1_33 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_630 ec4053_686_1_467) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_73 T) (ec4053_686_1_33 g)) (ec4053_686_1_265 g T) ec4053_686_1_630 ec4053_686_1_467 (ec4053_686_1_773 g T)

theorem ec4053_686_1_786 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) ec4053_686_1_28 ec4053_686_1_503 → @Eq.{1} Real ec4053_686_1_28 ec4053_686_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_510 ec4053_686_1_503) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T ec4053_686_1_69 ec4053_686_1_28 ec4053_686_1_510 ec4053_686_1_503 (ec4053_686_1_775 g T)

theorem ec4053_686_1_788 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_632) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_632 Bool.false (nat_lit 63) (ec4053_686_1_778 g T)

theorem ec4053_686_1_789 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_686_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_281) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_281 ec4053_686_1_29 (ec4053_686_1_663 g T) (ec4053_686_1_779 g T)

theorem ec4053_686_1_790 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) ec4053_686_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_281) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_281 ec4053_686_1_29 (ec4053_686_1_663 g T) (ec4053_686_1_779 g T)

theorem ec4053_686_1_793 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_357 g T) (ec4053_686_1_335 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_545 ec4053_686_1_636) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_717 g T (ec4053_686_1_357 g T) (ec4053_686_1_335 g T) ec4053_686_1_545 ec4053_686_1_636 (ec4053_686_1_704 g T ec4053_686_1_382 (ec4053_686_1_357 g T) (ec4053_686_1_698 g T) (ec4053_686_1_733 g T)) (ec4053_686_1_750 g T)

theorem ec4053_686_1_794 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4053_686_1_29)) (Nat.mul (nat_lit 10) ec4053_686_1_500) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_710 g T ec4053_686_1_29 ec4053_686_1_500 (nat_lit 10) (ec4053_686_1_789 g T)

theorem ec4053_686_1_795 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_613 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_635 ec4053_686_1_613) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_635 ec4053_686_1_613 Bool.false Bool.false (ec4053_686_1_788 g T)

theorem ec4053_686_1_796 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) ec4053_686_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_276) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_276 ec4053_686_1_31 (ec4053_686_1_660 g T) (ec4053_686_1_791 g T)

theorem ec4053_686_1_798 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_686_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_276) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_276 ec4053_686_1_31 (ec4053_686_1_660 g T) (ec4053_686_1_791 g T)

theorem ec4053_686_1_801 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_686_1_28) ec4053_686_1_501 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4053_686_1_83 ec4053_686_1_28)) (Nat.add ec4053_686_1_502 ec4053_686_1_501) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_718 g T ec4053_686_1_83 ec4053_686_1_28 ec4053_686_1_502 ec4053_686_1_501 (ec4053_686_1_794 g T)

theorem ec4053_686_1_802 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) ec4053_686_1_379 ec4053_686_1_487 → @Eq.{1} Real ec4053_686_1_379 ec4053_686_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_495 ec4053_686_1_487) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T ec4053_686_1_31 ec4053_686_1_379 ec4053_686_1_495 ec4053_686_1_487 (ec4053_686_1_798 g T)

theorem ec4053_686_1_803 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_545 ec4053_686_1_636) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_793 g T (ec4053_686_1_730 g T hT)

theorem ec4053_686_1_804 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_411 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_256) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_256 (ec4053_686_1_411 g T) (ec4053_686_1_647 g T) (ec4053_686_1_797 g T)

theorem ec4053_686_1_807 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) ec4053_686_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_229) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_229 ec4053_686_1_379 (ec4053_686_1_629 g T) (ec4053_686_1_806 g T)

theorem ec4053_686_1_809 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_686_1_379) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_229) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_229 ec4053_686_1_379 (ec4053_686_1_629 g T) (ec4053_686_1_806 g T)

theorem ec4053_686_1_810 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_656) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_709 g T ec4053_686_1_656 Bool.false (nat_lit 63) (ec4053_686_1_803 g T hT)

theorem ec4053_686_1_811 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_357 g T) ec4053_686_1_309) ec4053_686_1_611 → @LE.le.{0} Real Real.instLE (ec4053_686_1_411 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_357 g T) ec4053_686_1_309) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_494 ec4053_686_1_611) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_715 g T (ec4053_686_1_411 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_357 g T) ec4053_686_1_309) ec4053_686_1_494 ec4053_686_1_611 (ec4053_686_1_804 g T)

theorem ec4053_686_1_812 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec4053_686_1_298 g) (ec4053_686_1_33 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_529 ec4053_686_1_541) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_756 g T (ec4053_686_1_706 g T ec4053_686_1_368 (ec4053_686_1_33 g) (ec4053_686_1_695 g T) (ec4053_686_1_735 g T))

theorem ec4053_686_1_814 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_265 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_185) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_185 (ec4053_686_1_265 g T) (ec4053_686_1_606 g T) (ec4053_686_1_808 g T)

theorem ec4053_686_1_816 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_34 g) ec4053_686_1_513 → @LE.le.{0} Real Real.instLE ec4053_686_1_379 (ec4053_686_1_34 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_486 ec4053_686_1_513) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_715 g T ec4053_686_1_379 (ec4053_686_1_34 g) ec4053_686_1_486 ec4053_686_1_513 (ec4053_686_1_809 g T)

theorem ec4053_686_1_817 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_649 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_657 ec4053_686_1_649) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_714 g T ec4053_686_1_657 ec4053_686_1_649 Bool.false Bool.false (ec4053_686_1_810 g T hT)

theorem ec4053_686_1_818 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_529 ec4053_686_1_541) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_812 g T (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec4053_686_1_285 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_big g) (ec4053_686_1_726 g))

theorem ec4053_686_1_819 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_160 (ec4053_686_1_540 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_160 (ec4053_686_1_409 g T) (ec4053_686_1_540 g) (ec4053_686_1_813 g T)

theorem ec4053_686_1_820 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_409 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_160) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_160 (ec4053_686_1_409 g T) (ec4053_686_1_540 g) (ec4053_686_1_813 g T)

theorem ec4053_686_1_823 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_623) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_623 Bool.false (nat_lit 63) (ec4053_686_1_818 g T)

theorem ec4053_686_1_824 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_95 (ec4053_686_1_432 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_95 ec4053_686_1_301 (ec4053_686_1_432 g) (ec4053_686_1_819 g T)

theorem ec4053_686_1_825 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) ec4053_686_1_301 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_95) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_95 ec4053_686_1_301 (ec4053_686_1_432 g) (ec4053_686_1_819 g T)

theorem ec4053_686_1_826 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_686_1_301) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_95) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_95 ec4053_686_1_301 (ec4053_686_1_432 g) (ec4053_686_1_819 g T)

theorem ec4053_686_1_827 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_465 g T) ec4053_686_1_537 → @Eq.{1} Real (ec4053_686_1_465 g T) (ec4053_686_1_409 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_451 ec4053_686_1_537) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T (ec4053_686_1_409 g T) (ec4053_686_1_465 g T) ec4053_686_1_451 ec4053_686_1_537 (ec4053_686_1_820 g T)

theorem ec4053_686_1_829 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_50 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_48 (ec4053_686_1_50 g) (ec4053_686_1_378 g) (ec4053_686_1_824 g T)

theorem ec4053_686_1_830 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_48 (ec4053_686_1_378 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_48 (ec4053_686_1_50 g) (ec4053_686_1_378 g) (ec4053_686_1_824 g T)

theorem ec4053_686_1_831 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_50 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_48) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_48 (ec4053_686_1_50 g) (ec4053_686_1_378 g) (ec4053_686_1_824 g T)

theorem ec4053_686_1_832 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4053_686_1_301)) (Nat.mul (nat_lit 594) ec4053_686_1_439) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_710 g T ec4053_686_1_301 ec4053_686_1_439 (nat_lit 594) (ec4053_686_1_826 g T)

theorem ec4053_686_1_833 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec4053_686_1_301) (Nat.mul (nat_lit 1) ec4053_686_1_444) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_716 g T ec4053_686_1_301 ec4053_686_1_444 (nat_lit 1) (ec4053_686_1_825 g T)

theorem ec4053_686_1_834 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) ec4053_686_1_29 ec4053_686_1_497 → @Eq.{1} Real ec4053_686_1_29 ec4053_686_1_301 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_439 ec4053_686_1_497) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T ec4053_686_1_301 ec4053_686_1_29 ec4053_686_1_439 ec4053_686_1_497 (ec4053_686_1_826 g T)

theorem ec4053_686_1_835 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_298 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec4053_686_1_39 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_538 ec4053_686_1_525) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_755 g T (ec4053_686_1_752 g T)

theorem ec4053_686_1_836 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_538 ec4053_686_1_525) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_835 g T (ec4053_686_1_219 g).2.1

theorem ec4053_686_1_837 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_688 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_627 ec4053_686_1_688) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_627 ec4053_686_1_688 Bool.false Bool.false (ec4053_686_1_823 g T)

theorem ec4053_686_1_838 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec4053_686_1_34 g) (ec4053_686_1_39 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_514 ec4053_686_1_533) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_764 g T (ec4053_686_1_745 g T)

theorem ec4053_686_1_841 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (ec4053_686_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 ec4053_686_1_10) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T ec4053_686_1_10 (ec4053_686_1_304 g) ec4053_686_1_170 (ec4053_686_1_830 g T)

theorem ec4053_686_1_842 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_304 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 ec4053_686_1_10) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T ec4053_686_1_10 (ec4053_686_1_304 g) ec4053_686_1_170 (ec4053_686_1_830 g T)

theorem ec4053_686_1_843 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T) ec4053_686_1_10 ec4053_686_1_170 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_707 g T ec4053_686_1_10 (ec4053_686_1_304 g) ec4053_686_1_170 (ec4053_686_1_830 g T)

theorem ec4053_686_1_844 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec4053_686_1_50 g)) (Nat.mul (nat_lit 3) ec4053_686_1_435) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_716 g T (ec4053_686_1_50 g) ec4053_686_1_435 (nat_lit 3) (ec4053_686_1_829 g T)

theorem ec4053_686_1_845 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_300 g) ec4053_686_1_509 → @Eq.{1} Real (ec4053_686_1_50 g) (ec4053_686_1_300 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_434 ec4053_686_1_509) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_717 g T (ec4053_686_1_50 g) (ec4053_686_1_300 g) ec4053_686_1_434 ec4053_686_1_509 (ec4053_686_1_831 g T)

theorem ec4053_686_1_846 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) ec4053_686_1_85 ec4053_686_1_511 → @LE.le.{0} Real Real.instLE ec4053_686_1_314 ec4053_686_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_452 ec4053_686_1_511) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_715 g T ec4053_686_1_314 ec4053_686_1_85 ec4053_686_1_452 ec4053_686_1_511 (ec4053_686_1_832 g T)

theorem ec4053_686_1_847 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_622) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_622 Bool.false (nat_lit 63) (ec4053_686_1_836 g T)

theorem ec4053_686_1_848 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) ec4053_686_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_410 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_706 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2023152)) (ec4053_686_1_843 g T)

theorem ec4053_686_1_849 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2023152) ec4053_686_1_410 (ec4053_686_1_703 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_686_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_410 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_704 g T (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2023152)) (ec4053_686_1_843 g T)

theorem ec4053_686_1_851 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_304 g))) ec4053_686_1_430 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec4053_686_1_705 g T) (ec4053_686_1_304 g) ec4053_686_1_430 (ec4053_686_1_841 g T)

theorem ec4053_686_1_853 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec4053_686_1_50 g)) ec4053_686_1_445 → @Eq.{1} Real (ec4053_686_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec4053_686_1_50 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_427 ec4053_686_1_445) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_717 g T (ec4053_686_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec4053_686_1_50 g)) ec4053_686_1_427 ec4053_686_1_445 (ec4053_686_1_842 g T)

theorem ec4053_686_1_855 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_514 ec4053_686_1_533) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_838 g T (ec4053_686_1_725 g)

theorem ec4053_686_1_857 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_667 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_625 ec4053_686_1_667) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_625 ec4053_686_1_667 Bool.false Bool.false (ec4053_686_1_847 g T)

theorem ec4053_686_1_858 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) ec4053_686_1_301 ec4053_686_1_444 → @Eq.{1} Real ec4053_686_1_301 ec4053_686_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_422 ec4053_686_1_444) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T ec4053_686_1_81 ec4053_686_1_301 ec4053_686_1_422 ec4053_686_1_444 (ec4053_686_1_849 g T)

theorem ec4053_686_1_859 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (ec4053_686_1_316 g) ec4053_686_1_551 → @Eq.{1} Real (ec4053_686_1_316 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_304 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_430 ec4053_686_1_551) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_304 g)) (ec4053_686_1_316 g) ec4053_686_1_430 ec4053_686_1_551 (ec4053_686_1_851 g T)

theorem ec4053_686_1_860 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 6271)) ec4053_686_1_619) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_619 Bool.false (nat_lit 6271) (ec4053_686_1_855 g T)

theorem ec4053_686_1_861 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add (nat_lit 0) ec4053_686_1_419) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_712 g T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_686_1_81 (nat_lit 0) ec4053_686_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4053_686_1_705 g T)) (ec4053_686_1_848 g T)

theorem ec4053_686_1_862 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add (nat_lit 0) ec4053_686_1_419) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_861 g T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec4053_686_1_864 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 182685)) ec4053_686_1_425) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_425 Bool.true (nat_lit 182685) (ec4053_686_1_862 g T)

theorem ec4053_686_1_866 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_300 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec4053_686_1_34 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_512 ec4053_686_1_526) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_768 g T (ec4053_686_1_763 g T)

theorem ec4053_686_1_867 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_512 ec4053_686_1_526) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_866 g T (ec4053_686_1_220 g).2.1

theorem ec4053_686_1_868 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_316 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_686_1_304 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_430 ec4053_686_1_551) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_859 g T (ec4053_686_1_706 g T ec4053_686_1_407 (ec4053_686_1_316 g) (ec4053_686_1_702 g T) (ec4053_686_1_708 g T))

theorem ec4053_686_1_870 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_430 ec4053_686_1_551) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_868 g T (ec4053_686_1_305 g).1

theorem ec4053_686_1_875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 191)) ec4053_686_1_615) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_615 Bool.false (nat_lit 191) (ec4053_686_1_867 g T)

theorem ec4053_686_1_876 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_608) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_608 Bool.false (nat_lit 63) (ec4053_686_1_870 g T)

theorem ec4053_686_1_877 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_357 g T) ec4053_686_1_309) (Nat.add ec4053_686_1_547 ec4053_686_1_448) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_711 g T (ec4053_686_1_357 g T) ec4053_686_1_309 ec4053_686_1_547 ec4053_686_1_448 (ec4053_686_1_706 g T ec4053_686_1_382 (ec4053_686_1_357 g T) (ec4053_686_1_698 g T) (ec4053_686_1_733 g T)) (ec4053_686_1_833 g T)

theorem ec4053_686_1_880 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_465 g T) (ec4053_686_1_409 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_451 ec4053_686_1_537) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_827 g T (ec4053_686_1_740 g T)

theorem ec4053_686_1_882 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec4053_686_1_28 ec4053_686_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_510 ec4053_686_1_503) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_786 g T (ec4053_686_1_781 g T)

theorem ec4053_686_1_883 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_510 ec4053_686_1_503) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_882 g T ec4053_686_1_112

theorem ec4053_686_1_884 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 5503)) ec4053_686_1_609) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_609 Bool.false (nat_lit 5503) (ec4053_686_1_883 g T)

theorem ec4053_686_1_885 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_451 ec4053_686_1_537) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_880 g T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec4053_686_1_454 g T) (ec4053_686_1_406 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec4053_686_1_225 g T) (ec4053_686_1_370 g) (ec4053_686_1_312 g) (ec4053_686_1_454 g T) (ec4053_686_1_406 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec4053_686_1_292 g T (ec4053_686_1_370 g)) (ec4053_686_1_454 g T) (ec4053_686_1_505 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec4053_686_1_225 g T) (ec4053_686_1_370 g) (ec4053_686_1_325 g T) (ec4053_686_1_426 g) (ec4053_686_1_505 g T) (ec4053_686_1_67 T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec4053_686_1_272 T) (ec4053_686_1_266 g) (ec4053_686_1_325 g T) (ec4053_686_1_60 T) (ec4053_686_1_27 g) (ec4053_686_1_178 T (ec4053_686_1_266 g) (ec4053_686_1_266 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec4053_686_1_266 g)))) (ec4053_686_1_373 g) (ec4053_686_1_53 T (ec4053_686_1_266 g) (ec4053_686_1_426 g) (ec4053_686_1_482 g) (ec4053_686_1_624 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec4053_686_1_414 g T) (ec4053_686_1_266 g) (ec4053_686_1_491 g T) (ec4053_686_1_505 g T) (ec4053_686_1_27 g) (ec4053_686_1_674 g T) (ec4053_686_1_61 T (ec4053_686_1_266 g) (ec4053_686_1_426 g) (ec4053_686_1_482 g) (ec4053_686_1_624 g)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec4053_686_1_406 g T)) (ec4053_686_1_564 g)))

theorem ec4053_686_1_886 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec4053_686_1_379 (ec4053_686_1_34 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_486 ec4053_686_1_513) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_816 g T (ec4053_686_1_759 g T)

theorem ec4053_686_1_887 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_604) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_604 Bool.false (nat_lit 63) (ec4053_686_1_885 g T)

theorem ec4053_686_1_888 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_661 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_612 ec4053_686_1_661) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_612 ec4053_686_1_661 Bool.false Bool.false (ec4053_686_1_884 g T)

theorem ec4053_686_1_889 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4053_686_1_83 ec4053_686_1_28)) (Nat.add ec4053_686_1_502 ec4053_686_1_501) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_801 g T (ec4053_686_1_780 g T)

theorem ec4053_686_1_890 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_486 ec4053_686_1_513) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_886 g T (ec4053_686_1_723 g)

theorem ec4053_686_1_891 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_599 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_607 ec4053_686_1_599) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_607 ec4053_686_1_599 Bool.false Bool.false (ec4053_686_1_887 g T)

theorem ec4053_686_1_892 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) ec4053_686_1_31 ec4053_686_1_496 → @Eq.{1} Real ec4053_686_1_31 ec4053_686_1_201 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_603 ec4053_686_1_496) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_713 g T ec4053_686_1_201 ec4053_686_1_31 ec4053_686_1_603 ec4053_686_1_496 (ec4053_686_1_889 g T)

theorem ec4053_686_1_893 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 5503)) ec4053_686_1_602) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_602 Bool.false (nat_lit 5503) (ec4053_686_1_890 g T)

theorem ec4053_686_1_895 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_621 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_605 ec4053_686_1_621) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_605 ec4053_686_1_621 Bool.false Bool.false (ec4053_686_1_893 g T)

theorem ec4053_686_1_896 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_265 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_73 T) (ec4053_686_1_33 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_630 ec4053_686_1_467) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_785 g T (ec4053_686_1_814 g T)

theorem ec4053_686_1_897 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_50 g) (ec4053_686_1_300 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_434 ec4053_686_1_509) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_845 g T (ec4053_686_1_766 g T)

theorem ec4053_686_1_898 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_434 ec4053_686_1_509) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_897 g T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec4053_686_1_25 g) (ec4053_686_1_287 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale_S g))

theorem ec4053_686_1_899 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_630 ec4053_686_1_467) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_896 g T ((ec4053_686_1_119 g T).2.2.2.2.2.2.2.2.2.2.1 (ec4053_686_1_729 g T hT))

theorem ec4053_686_1_900 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec4053_686_1_379 ec4053_686_1_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_495 ec4053_686_1_487) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_802 g T (ec4053_686_1_807 g T)

theorem ec4053_686_1_901 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_495 ec4053_686_1_487) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_900 g T ec4053_686_1_508

theorem ec4053_686_1_902 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 191)) ec4053_686_1_597) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_597 Bool.false (nat_lit 191) (ec4053_686_1_898 g T)

theorem ec4053_686_1_903 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_648) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_709 g T ec4053_686_1_648 Bool.false (nat_lit 63) (ec4053_686_1_899 g T hT)

theorem ec4053_686_1_904 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 5503)) ec4053_686_1_596) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_596 Bool.false (nat_lit 5503) (ec4053_686_1_901 g T)

theorem ec4053_686_1_905 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec4053_686_1_314 ec4053_686_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_452 ec4053_686_1_511) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_846 g T (ec4053_686_1_776 g T)

theorem ec4053_686_1_906 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_452 ec4053_686_1_511) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_905 g T ec4053_686_1_222

theorem ec4053_686_1_907 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_655 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_598 ec4053_686_1_655) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_598 ec4053_686_1_655 Bool.false Bool.false (ec4053_686_1_902 g T)

theorem ec4053_686_1_908 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec4053_686_1_29 ec4053_686_1_301 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_439 ec4053_686_1_497) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_834 g T (ec4053_686_1_790 g T)

theorem ec4053_686_1_909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_439 ec4053_686_1_497) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_908 g T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec4053_686_1_910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 214)) ec4053_686_1_600) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_600 Bool.false (nat_lit 214) (ec4053_686_1_906 g T)

theorem ec4053_686_1_911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 55039)) ec4053_686_1_594) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_594 Bool.false (nat_lit 55039) (ec4053_686_1_909 g T)

theorem ec4053_686_1_912 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_438 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_601 ec4053_686_1_438) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_601 ec4053_686_1_438 Bool.false Bool.true (ec4053_686_1_910 g T)

theorem ec4053_686_1_914 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_635 ec4053_686_1_613) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_795 g T (ec4053_686_1_876 g T)

theorem ec4053_686_1_915 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec4053_686_1_301 ec4053_686_1_81 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_422 ec4053_686_1_444) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_858 g T (ec4053_686_1_825 g T)

theorem ec4053_686_1_916 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_422 ec4053_686_1_444) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_915 g T ec4053_686_1_358

theorem ec4053_686_1_917 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec4053_686_1_304 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec4053_686_1_50 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_427 ec4053_686_1_445) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_853 g T (ec4053_686_1_844 g T)

theorem ec4053_686_1_918 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_427 ec4053_686_1_445) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_917 g T (ec4053_686_1_249 g).2.1

theorem ec4053_686_1_919 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 182685)) ec4053_686_1_565) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_565 Bool.false (nat_lit 182685) (ec4053_686_1_916 g T)

theorem ec4053_686_1_920 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec4053_686_1_411 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_686_1_357 g T) ec4053_686_1_309) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_494 ec4053_686_1_611) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_811 g T (ec4053_686_1_877 g T)

theorem ec4053_686_1_922 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec4053_686_1_573) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_573 Bool.false (nat_lit 63) (ec4053_686_1_918 g T)

theorem ec4053_686_1_923 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_618 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_577 ec4053_686_1_618) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_577 ec4053_686_1_618 Bool.false Bool.false (ec4053_686_1_919 g T)

theorem ec4053_686_1_925 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_658 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_590 ec4053_686_1_658) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_590 ec4053_686_1_658 Bool.false Bool.false (ec4053_686_1_922 g T)

theorem ec4053_686_1_927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec4053_686_1_31 ec4053_686_1_201 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_603 ec4053_686_1_496) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_892 g T (ec4053_686_1_796 g T)

theorem ec4053_686_1_928 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_603 ec4053_686_1_496) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_927 g T ec4053_686_1_214

theorem ec4053_686_1_929 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.mul (Nat.succ (nat_lit 5503)) ec4053_686_1_638) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_709 g T ec4053_686_1_638 Bool.false (nat_lit 5503) (ec4053_686_1_928 g T)

theorem ec4053_686_1_930 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_595 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_639 ec4053_686_1_595) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_639 ec4053_686_1_595 Bool.false Bool.false (ec4053_686_1_929 g T)

theorem ec4053_686_1_931 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_657 ec4053_686_1_649) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_817 g T hT (ec4053_686_1_903 g T hT)

theorem ec4053_686_1_932 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_605 ec4053_686_1_621) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_895 g T (ec4053_686_1_860 g T)

theorem ec4053_686_1_933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_601 ec4053_686_1_438) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_912 g T (ec4053_686_1_864 g T)

theorem ec4053_686_1_934 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_677 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_637 ec4053_686_1_677) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_637 ec4053_686_1_677 Bool.true Bool.false (ec4053_686_1_933 g T)

theorem ec4053_686_1_935 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_625 ec4053_686_1_667) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_857 g T (ec4053_686_1_914 g T)

theorem ec4053_686_1_936 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_675 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_687 ec4053_686_1_675) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_687 ec4053_686_1_675 Bool.false Bool.false (ec4053_686_1_935 g T)

theorem ec4053_686_1_937 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_607 ec4053_686_1_599) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_891 g T (ec4053_686_1_904 g T)

theorem ec4053_686_1_938 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_577 ec4053_686_1_618) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_923 g T (ec4053_686_1_875 g T)

theorem ec4053_686_1_939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_627 ec4053_686_1_688) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_837 g T (ec4053_686_1_931 g T hT)

theorem ec4053_686_1_942 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_692 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_696 ec4053_686_1_692) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec4053_686_1_714 g T ec4053_686_1_696 ec4053_686_1_692 Bool.false Bool.true (ec4053_686_1_939 g T hT)

theorem ec4053_686_1_943 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_639 ec4053_686_1_595) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_930 g T (ec4053_686_1_911 g T)

theorem ec4053_686_1_944 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_612 ec4053_686_1_661) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_888 g T (ec4053_686_1_932 g T)

theorem ec4053_686_1_945 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_681 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_668 ec4053_686_1_681) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_668 ec4053_686_1_681 Bool.false Bool.false (ec4053_686_1_943 g T)

theorem ec4053_686_1_946 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_598 ec4053_686_1_655) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_907 g T (ec4053_686_1_938 g T)

theorem ec4053_686_1_947 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_590 ec4053_686_1_658) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_925 g T (ec4053_686_1_937 g T)

theorem ec4053_686_1_948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_637 ec4053_686_1_677) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_934 g T (ec4053_686_1_946 g T)

theorem ec4053_686_1_949 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_701 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_693 ec4053_686_1_701) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_693 ec4053_686_1_701 Bool.true Bool.false (ec4053_686_1_948 g T)

theorem ec4053_686_1_950 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_668 ec4053_686_1_681) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_945 g T (ec4053_686_1_944 g T)

theorem ec4053_686_1_951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_719 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_699 ec4053_686_1_719) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_699 ec4053_686_1_719 Bool.false Bool.true (ec4053_686_1_950 g T)

theorem ec4053_686_1_952 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_687 ec4053_686_1_675) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_936 g T (ec4053_686_1_947 g T)

theorem ec4053_686_1_953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_693 ec4053_686_1_701) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_949 g T (ec4053_686_1_952 g T)

theorem ec4053_686_1_954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) ec4053_686_1_731 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add ec4053_686_1_720 ec4053_686_1_731) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_686_1_714 g T ec4053_686_1_720 ec4053_686_1_731 Bool.true Bool.true (ec4053_686_1_953 g T)

@[reducible] noncomputable def ec4053_1551_1_369 :
    Nat :=
  ec4053_1551_1_270 ec4053_1551_1_39

@[reducible] noncomputable def ec4053_1551_1_375 :
    Nat :=
  Nat.mul (nat_lit 7) ec4053_1551_1_321

@[reducible] noncomputable def ec4053_1551_1_388 :
    Nat :=
  ec4053_1551_1_281 ec4053_1551_1_39

@[reducible] noncomputable def ec4053_1551_1_411 :
    Nat :=
  ec4053_1551_1_281 ec4053_1551_1_97

@[reducible] noncomputable def ec4053_1551_1_420 :
    Nat :=
  ec4053_1551_1_270 ec4053_1551_1_97

@[reducible] noncomputable def ec4053_1551_1_426 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_1551_1_369

@[reducible] noncomputable def ec4053_1551_1_430 :
    Nat :=
  ec4053_1551_1_270 ec4053_1551_1_131

@[reducible] noncomputable def ec4053_1551_1_438 :
    Nat :=
  ec4053_1551_1_281 ec4053_1551_1_131

@[reducible] noncomputable def ec4053_1551_1_455 :
    Nat :=
  Nat.add ec4053_1551_1_259 ec4053_1551_1_327

@[reducible] noncomputable def ec4053_1551_1_458 :
    Nat :=
  Nat.add ec4053_1551_1_248 ec4053_1551_1_371

@[reducible] noncomputable def ec4053_1551_1_465 :
    Nat :=
  ec4053_1551_1_267 ec4053_1551_1_371

@[reducible] noncomputable def ec4053_1551_1_491 :
    Nat :=
  Nat.add ec4053_1551_1_331 ec4053_1551_1_411

@[reducible] noncomputable def ec4053_1551_1_515 :
    Nat :=
  Nat.add ec4053_1551_1_426 ec4053_1551_1_375

@[reducible] noncomputable def ec4053_1551_1_522 :
    Nat :=
  ec4053_1551_1_19 ec4053_1551_1_491

@[reducible] noncomputable def ec4053_1551_1_528 :
    Nat :=
  Nat.add ec4053_1551_1_388 ec4053_1551_1_438

@[reducible] noncomputable def ec4053_1551_1_547 :
    Nat :=
  Nat.add ec4053_1551_1_300 ec4053_1551_1_458

@[reducible] noncomputable def ec4053_1551_1_619 :
    Nat :=
  Nat.add ec4053_1551_1_420 ec4053_1551_1_528

@[reducible] noncomputable def ec4053_1551_1_637 :
    Nat :=
  ec4053_1551_1_19 ec4053_1551_1_619

@[reducible] noncomputable def ec4053_1551_1_757 :
    Nat :=
  Nat.add ec4053_1551_1_522 ec4053_1551_1_637

theorem ec4053_1551_1_827 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_226 (ec4053_1551_1_824 g)

theorem ec4053_1551_1_828 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_164 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_214 (ec4053_1551_1_824 g)

theorem ec4053_1551_1_829 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g) ec4053_1551_1_164 (ec4053_1551_1_824 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_266 (ec4053_1551_1_824 g)

theorem ec4053_1551_1_830 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_164 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_261 (ec4053_1551_1_824 g)

theorem ec4053_1551_1_875 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_850 g) ec4053_1551_1_100 ec4053_1551_1_321 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_850 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4053_1551_1_100) (Nat.mul n ec4053_1551_1_321) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_850 g) ec4053_1551_1_100 ec4053_1551_1_321

theorem ec4053_1551_1_909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g) ec4053_1551_1_98 (ec4053_1551_1_788 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_827 g ec4053_1551_1_98 (ec4053_1551_1_570 g) (ec4053_1551_1_788 g) (ec4053_1551_1_829 g)

theorem ec4053_1551_1_910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g)) (ec4053_1551_1_570 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_164 ec4053_1551_1_98) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_828 g ec4053_1551_1_98 (ec4053_1551_1_570 g) (ec4053_1551_1_788 g) (ec4053_1551_1_829 g)

theorem ec4053_1551_1_937 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g) ec4053_1551_1_11 ec4053_1551_1_486 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_827 g ec4053_1551_1_11 (ec4053_1551_1_734 g) ec4053_1551_1_486 (ec4053_1551_1_909 g)

theorem ec4053_1551_1_1097 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_570 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 52) ec4053_1551_1_87 (ec4053_1551_1_649 g) (Nat.add ec4053_1551_1_455 ec4053_1551_1_358) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_570 g) (nat_lit 0) (ec4053_1551_1_116 ec4053_1551_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4053_1551_1_711 g)) (ec4053_1551_1_706 g ec4053_1551_1_45 (ec4053_1551_1_570 g) ec4053_1551_1_329 (ec4053_1551_1_705 g)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_711 g) ec4053_1551_1_455 ec4053_1551_1_358 Bool.true Bool.true (ec4053_1551_1_712 g ec4053_1551_1_194 (ec4053_1551_1_588 g) ec4053_1551_1_259 ec4053_1551_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_711 g) ec4053_1551_1_100 ec4053_1551_1_143 (nat_lit 3) (ec4053_1551_1_706 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec4053_1551_1_842 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_711 g) (ec4053_1551_1_570 g) ec4053_1551_1_220 (nat_lit 10) (ec4053_1551_1_710 g ec4053_1551_1_45 (ec4053_1551_1_570 g) ec4053_1551_1_329 (ec4053_1551_1_705 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 160) ec4053_1551_1_264 (ec4053_1551_1_835 g) (Nat.add ec4053_1551_1_515 ec4053_1551_1_757) ec4053_1551_1_194 (ec4053_1551_1_588 g) (Nat.mul (nat_lit 3) ec4053_1551_1_321) (Nat.mul (nat_lit 10) ec4053_1551_1_430) (ec4053_1551_1_875 g (nat_lit 3) (ec4053_1551_1_947 g)) (ec4053_1551_1_855 g (ec4053_1551_1_570 g) ec4053_1551_1_430 (nat_lit 10) (ec4053_1551_1_846 g ec4053_1551_1_131 (ec4053_1551_1_570 g) (ec4053_1551_1_807 g) (ec4053_1551_1_844 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4053_1551_1_860 g ec4053_1551_1_515 ec4053_1551_1_757 Bool.true Bool.true (ec4053_1551_1_858 g ec4053_1551_1_460 ec4053_1551_1_198 ec4053_1551_1_426 ec4053_1551_1_375 (ec4053_1551_1_855 g ec4053_1551_1_453 ec4053_1551_1_369 (nat_lit 10) (ec4053_1551_1_846 g ec4053_1551_1_39 ec4053_1551_1_453 ec4053_1551_1_343 (ec4053_1551_1_939 g))) (ec4053_1551_1_875 g (nat_lit 7) (ec4053_1551_1_947 g)) ec4053_1551_1_946) (ec4053_1551_1_860 g ec4053_1551_1_522 ec4053_1551_1_637 Bool.true Bool.false (ec4053_1551_1_857 g ec4053_1551_1_491 Bool.true (nat_lit 9) (ec4053_1551_1_858 g ec4053_1551_1_100 (ec4053_1551_1_734 g) ec4053_1551_1_331 ec4053_1551_1_411 (ec4053_1551_1_846 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 160)) (ec4053_1551_1_944 g)) (ec4053_1551_1_847 g ec4053_1551_1_97 (ec4053_1551_1_734 g) ec4053_1551_1_566 (ec4053_1551_1_914 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec4053_1551_1_100 (ec4053_1551_1_115 g) (ec4053_1551_1_734 g) ((ec4053_1551_1_53 g).2 (ec4053_1551_1_955 g)) (ec4053_1551_1_1094 g h)))) (ec4053_1551_1_857 g ec4053_1551_1_619 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4053_1551_1_850 g) (ec4053_1551_1_734 g) (ec4053_1551_1_700 g) ec4053_1551_1_420 ec4053_1551_1_528 (ec4053_1551_1_846 g ec4053_1551_1_97 (ec4053_1551_1_734 g) ec4053_1551_1_566 (ec4053_1551_1_914 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4053_1551_1_850 g) ec4053_1551_1_453 (ec4053_1551_1_570 g) ec4053_1551_1_388 ec4053_1551_1_438 (ec4053_1551_1_847 g ec4053_1551_1_39 ec4053_1551_1_453 ec4053_1551_1_343 (ec4053_1551_1_939 g)) (ec4053_1551_1_847 g ec4053_1551_1_131 (ec4053_1551_1_570 g) (ec4053_1551_1_807 g) (ec4053_1551_1_844 g))) (ec4053_1551_1_730 g))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_711 g) ec4053_1551_1_253 Bool.true (nat_lit 2) (ec4053_1551_1_712 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_100 (nat_lit 0) ec4053_1551_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4053_1551_1_711 g)) (ec4053_1551_1_710 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec4053_1551_1_842 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

theorem ec4053_1551_1_1098 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) (Nat.add ec4053_1551_1_941 ec4053_1551_1_945) (ec4053_1551_1_1093 g (ec4053_1551_1_930 g ec4053_1551_1_906 ec4053_1551_1_935 Bool.true Bool.true (ec4053_1551_1_1086 g (ec4053_1551_1_1058 g (ec4053_1551_1_934 g ec4053_1551_1_791 Bool.true (nat_lit 419430399) (ec4053_1551_1_1027 g (ec4053_1551_1_1095 g h))))) (ec4053_1551_1_930 g ec4053_1551_1_893 ec4053_1551_1_904 Bool.true Bool.true (ec4053_1551_1_1083 g (ec4053_1551_1_934 g ec4053_1551_1_820 Bool.false (nat_lit 419430399) (ec4053_1551_1_1073 g ((ec4053_1551_1_551 g).2.2.2.2.1 (ec4053_1551_1_1097 g h))))) (ec4053_1551_1_930 g ec4053_1551_1_776 ec4053_1551_1_894 Bool.false Bool.true (ec4053_1551_1_934 g ec4053_1551_1_763 Bool.false (nat_lit 419430399) (ec4053_1551_1_1054 g (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec4053_1551_1_169 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.card_le g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec4053_1551_1_169 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4053_1551_1_169 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec4053_1551_1_570 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4053_1551_1_169 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_470 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec4053_1551_1_570 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec4053_1551_1_551 g).1 (ec4053_1551_1_956 g)) (ec4053_1551_1_1097 g h)))))) (ec4053_1551_1_930 g ec4053_1551_1_822 ec4053_1551_1_821 Bool.false Bool.true (ec4053_1551_1_934 g ec4053_1551_1_819 Bool.false (nat_lit 419430399) (ec4053_1551_1_1075 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec4053_1551_1_734 g) (ec4053_1551_1_570 g) (ec4053_1551_1_1096 g h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_824 g) (Nat.add ec4053_1551_1_547 ec4053_1551_1_465) (ec4053_1551_1_734 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4053_1551_1_570 g)) ec4053_1551_1_342 (Nat.mul (nat_lit 2) ec4053_1551_1_385) (ec4053_1551_1_828 g ec4053_1551_1_11 (ec4053_1551_1_734 g) ec4053_1551_1_486 (ec4053_1551_1_909 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_826 g) (ec4053_1551_1_570 g) ec4053_1551_1_385 (nat_lit 2) (ec4053_1551_1_830 g ec4053_1551_1_98 (ec4053_1551_1_570 g) (ec4053_1551_1_788 g) (ec4053_1551_1_829 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_826 g) ec4053_1551_1_547 ec4053_1551_1_465 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4053_1551_1_826 g) (ec4053_1551_1_734 g) (ec4053_1551_1_700 g) ec4053_1551_1_300 ec4053_1551_1_458 (ec4053_1551_1_830 g ec4053_1551_1_11 (ec4053_1551_1_734 g) ec4053_1551_1_486 (ec4053_1551_1_909 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4053_1551_1_826 g) ec4053_1551_1_453 (ec4053_1551_1_570 g) ec4053_1551_1_248 ec4053_1551_1_371 (ec4053_1551_1_828 g (nat_lit 1) ec4053_1551_1_453 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4053_1551_1_937 g)) (ec4053_1551_1_910 g)) (ec4053_1551_1_730 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_1551_1_826 g) ec4053_1551_1_453 (ec4053_1551_1_570 g) ec4053_1551_1_216 ec4053_1551_1_371 (ec4053_1551_1_830 g (nat_lit 1) ec4053_1551_1_453 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4053_1551_1_937 g)) (ec4053_1551_1_910 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 59638170120) ec4053_1551_1_129 (ec4053_1551_1_758 g) (Nat.add ec4053_1551_1_500 ec4053_1551_1_609) ec4053_1551_1_453 (ec4053_1551_1_570 g) (ec4053_1551_1_186 ec4053_1551_1_22) (ec4053_1551_1_176 ec4053_1551_1_90) (ec4053_1551_1_770 g ec4053_1551_1_22 ec4053_1551_1_453 ec4053_1551_1_334 (ec4053_1551_1_890 g)) (ec4053_1551_1_769 g ec4053_1551_1_90 (ec4053_1551_1_570 g) ec4053_1551_1_559 (ec4053_1551_1_766 g)) (nat_lit 99) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec4053_1551_1_774 g ec4053_1551_1_500 ec4053_1551_1_609 Bool.true Bool.true (ec4053_1551_1_773 g ec4053_1551_1_476 Bool.true (nat_lit 9) (ec4053_1551_1_772 g ec4053_1551_1_460 ec4053_1551_1_198 ec4053_1551_1_382 ec4053_1551_1_299 (ec4053_1551_1_775 g ec4053_1551_1_453 ec4053_1551_1_309 (nat_lit 10) (ec4053_1551_1_769 g ec4053_1551_1_22 ec4053_1551_1_453 ec4053_1551_1_334 (ec4053_1551_1_890 g))) (ec4053_1551_1_771 g ec4053_1551_1_100 ec4053_1551_1_252 (nat_lit 7) (ec4053_1551_1_913 g)) ec4053_1551_1_946)) (ec4053_1551_1_774 g ec4053_1551_1_521 ec4053_1551_1_403 Bool.true Bool.true (ec4053_1551_1_773 g ec4053_1551_1_494 Bool.true (nat_lit 9) (ec4053_1551_1_772 g ec4053_1551_1_192 (ec4053_1551_1_588 g) ec4053_1551_1_288 ec4053_1551_1_410 (ec4053_1551_1_775 g ec4053_1551_1_100 ec4053_1551_1_247 (nat_lit 1490954233) (ec4053_1551_1_769 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 59638170120)) (ec4053_1551_1_905 g))) (ec4053_1551_1_771 g (ec4053_1551_1_570 g) ec4053_1551_1_400 (nat_lit 10) (ec4053_1551_1_770 g ec4053_1551_1_90 (ec4053_1551_1_570 g) ec4053_1551_1_559 (ec4053_1551_1_766 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5963817080) ec4053_1551_1_211 (ec4053_1551_1_834 g) (Nat.add ec4053_1551_1_514 ec4053_1551_1_759) ec4053_1551_1_192 (ec4053_1551_1_588 g) (Nat.mul (nat_lit 1490954233) ec4053_1551_1_333) (Nat.mul (nat_lit 10) ec4053_1551_1_435) (ec4053_1551_1_874 g (nat_lit 1490954233) (ec4053_1551_1_948 g)) (ec4053_1551_1_853 g (ec4053_1551_1_570 g) ec4053_1551_1_435 (nat_lit 10) (ec4053_1551_1_848 g ec4053_1551_1_142 (ec4053_1551_1_570 g) (ec4053_1551_1_806 g) (ec4053_1551_1_845 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4053_1551_1_854 g ec4053_1551_1_514 ec4053_1551_1_759 Bool.true Bool.true (ec4053_1551_1_856 g ec4053_1551_1_460 ec4053_1551_1_198 ec4053_1551_1_422 ec4053_1551_1_362 (ec4053_1551_1_853 g ec4053_1551_1_453 ec4053_1551_1_365 (nat_lit 10) (ec4053_1551_1_848 g ec4053_1551_1_0 ec4053_1551_1_453 ec4053_1551_1_346 (ec4053_1551_1_940 g))) (ec4053_1551_1_874 g (nat_lit 7) (ec4053_1551_1_948 g)) ec4053_1551_1_946) (ec4053_1551_1_854 g ec4053_1551_1_533 ec4053_1551_1_635 Bool.true Bool.false (ec4053_1551_1_859 g ec4053_1551_1_511 Bool.true (nat_lit 9) (ec4053_1551_1_856 g ec4053_1551_1_195 (ec4053_1551_1_734 g) ec4053_1551_1_366 ec4053_1551_1_416 (ec4053_1551_1_853 g ec4053_1551_1_100 ec4053_1551_1_332 (nat_lit 149095424) (ec4053_1551_1_848 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5963817080)) (ec4053_1551_1_943 g))) (ec4053_1551_1_843 g ec4053_1551_1_62 (ec4053_1551_1_734 g) ec4053_1551_1_565 (ec4053_1551_1_915 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 38453641472) ec4053_1551_1_140 (ec4053_1551_1_840 g) (Nat.add ec4053_1551_1_505 ec4053_1551_1_598) ec4053_1551_1_195 (ec4053_1551_1_734 g) (Nat.mul (nat_lit 149095424) ec4053_1551_1_255) (ec4053_1551_1_193 ec4053_1551_1_69) (ec4053_1551_1_876 g (nat_lit 149095424) (ec4053_1551_1_942 g)) (ec4053_1551_1_864 g ec4053_1551_1_69 (ec4053_1551_1_734 g) (ec4053_1551_1_765 g) (ec4053_1551_1_862 g)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_863 g) ec4053_1551_1_505 ec4053_1551_1_598 Bool.true Bool.true (ec4053_1551_1_869 g ec4053_1551_1_474 Bool.true (nat_lit 65535) (ec4053_1551_1_868 g ec4053_1551_1_207 (ec4053_1551_1_751 g) ec4053_1551_1_310 ec4053_1551_1_378 (ec4053_1551_1_866 g ec4053_1551_1_100 ec4053_1551_1_263 (nat_lit 146625) (ec4053_1551_1_864 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38453641472)) (ec4053_1551_1_938 g))) (ec4053_1551_1_867 g (ec4053_1551_1_749 g) ec4053_1551_1_296 (nat_lit 64) (ec4053_1551_1_861 g ec4053_1551_1_7 (ec4053_1551_1_749 g) ec4053_1551_1_323 (ec4053_1551_1_917 g))) (ec4053_1551_1_221 (ec4053_1551_1_789 g) (Nat.add ec4053_1551_1_478 ec4053_1551_1_499) ec4053_1551_1_207 (ec4053_1551_1_751 g) ec4053_1551_1_307 (Nat.mul (nat_lit 64) ec4053_1551_1_370) (ec4053_1551_1_805 g ec4053_1551_1_100 ec4053_1551_1_243 (nat_lit 146625) (ec4053_1551_1_798 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 587012)) (ec4053_1551_1_911 g))) (ec4053_1551_1_803 g (ec4053_1551_1_749 g) ec4053_1551_1_370 (nat_lit 64) (ec4053_1551_1_800 g ec4053_1551_1_66 (ec4053_1551_1_749 g) (ec4053_1551_1_469 g) (ec4053_1551_1_799 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4053_1551_1_1061 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_802 g) ec4053_1551_1_471 Bool.true (nat_lit 63) (ec4053_1551_1_804 g (ec4053_1551_1_179 g) (ec4053_1551_1_749 g) ec4053_1551_1_325 ec4053_1551_1_363 (ec4053_1551_1_800 g ec4053_1551_1_21 (ec4053_1551_1_179 g) ec4053_1551_1_289 (ec4053_1551_1_900 g)) (ec4053_1551_1_798 g ec4053_1551_1_66 (ec4053_1551_1_749 g) (ec4053_1551_1_469 g) (ec4053_1551_1_799 g)) (ec4053_1551_1_1095 g h))))))) (ec4053_1551_1_869 g ec4053_1551_1_575 Bool.true (nat_lit 63) (ec4053_1551_1_868 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4053_1551_1_749 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_734 g) ec4053_1551_1_190) ec4053_1551_1_381 ec4053_1551_1_479 (ec4053_1551_1_866 g (ec4053_1551_1_749 g) ec4053_1551_1_340 (nat_lit 65536) (ec4053_1551_1_864 g ec4053_1551_1_7 (ec4053_1551_1_749 g) ec4053_1551_1_323 (ec4053_1551_1_917 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4053_1551_1_863 g) (ec4053_1551_1_734 g) ec4053_1551_1_190 ec4053_1551_1_364 ec4053_1551_1_304 (ec4053_1551_1_861 g ec4053_1551_1_69 (ec4053_1551_1_734 g) (ec4053_1551_1_765 g) (ec4053_1551_1_862 g)) (ec4053_1551_1_876 g (nat_lit 1048576) (ec4053_1551_1_942 g))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4053_1551_1_734 g)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_734 g) (ec4053_1551_1_1096 g h))))))))) (ec4053_1551_1_859 g ec4053_1551_1_618 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4053_1551_1_851 g) (ec4053_1551_1_734 g) (ec4053_1551_1_700 g) ec4053_1551_1_424 ec4053_1551_1_529 (ec4053_1551_1_848 g ec4053_1551_1_62 (ec4053_1551_1_734 g) ec4053_1551_1_565 (ec4053_1551_1_915 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4053_1551_1_851 g) ec4053_1551_1_453 (ec4053_1551_1_570 g) ec4053_1551_1_395 ec4053_1551_1_433 (ec4053_1551_1_843 g ec4053_1551_1_0 ec4053_1551_1_453 ec4053_1551_1_346 (ec4053_1551_1_940 g)) (ec4053_1551_1_843 g ec4053_1551_1_142 (ec4053_1551_1_570 g) (ec4053_1551_1_806 g) (ec4053_1551_1_845 g))) (ec4053_1551_1_730 g)))))))) (ec4053_1551_1_773 g ec4053_1551_1_345 Bool.true (nat_lit 14909542259) (ec4053_1551_1_772 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_100 (nat_lit 0) ec4053_1551_1_252 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4053_1551_1_768 g)) (ec4053_1551_1_913 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))) (ec4053_1551_1_1080 g)))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec4053_1551_1_1099 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g)) (ec4053_1551_1_1098 g)

theorem ec4053_1551_1_1100 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec4053_1551_1_752 g) (ec4053_1551_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec4053_1551_1_752 g) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g)) ((by (try delta Semiring.toMonoid); exact (@ec4053_1551_1_15 (Real.log (ec4053_1551_1_359 (ec4053_1551_1_457 g) (ec4053_1551_1_78 g))) (ec4053_1551_1_570 g) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec4053_1551_1_550 _a) (ec4053_1551_1_115 g)) (Real.log_pow (ec4053_1551_1_457 g) (ec4053_1551_1_78 g))))) (ec4053_1551_1_1099 g)

theorem ec4053_1551_1_1101 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_425 ec4053_1551_1_487 (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_425 ec4053_1551_1_487 (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (ec4053_1551_1_752 g) (ec4053_1551_1_115 g)) ((by (try delta Distrib.toMul NonUnitalNonAssocSemiring.toDistrib NonAssocSemiring.toNonUnitalNonAssocSemiring); exact (@ec4053_1551_1_15 (Real.log (ec4053_1551_1_135 ec4053_1551_1_487 (ec4053_1551_1_596 g))) (ec4053_1551_1_752 g) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec4053_1551_1_115 g)) (@Real.log_mul ec4053_1551_1_487 (ec4053_1551_1_596 g) (@ec4053_1551_1_80 ec4053_1551_1_487 ec4053_1551_1_118 (@Mathlib.Meta.Positivity.pos_of_isNat.{0} Real ec4053_1551_1_487 (nat_lit 2) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec4053_1551_1_89 ec4053_1551_1_487 (nat_lit 2) (@Eq.refl.{1} Real (ec4053_1551_1_4 (ec4053_1551_1_9 ec4053_1551_1_153 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))))) (@Eq.refl.{1} Bool (Nat.ble ec4053_1551_1_94 (nat_lit 2))))) (@ec4053_1551_1_80 (ec4053_1551_1_596 g) ec4053_1551_1_118 (@pow_pos.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) Real.partialOrder (ec4053_1551_1_457 g) (@IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (@IsStrictOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec4053_1551_1_43) (ec4053_1551_1_8 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec4053_1551_1_89)))))) (ec4053_1551_1_233 (ec4053_1551_1_344 g))) (@LT.lt.{0} Nat instLTNat ec4053_1551_1_74 (ec4053_1551_1_344 g)) (@ec4053_1551_1_534 (ec4053_1551_1_344 g)) (ec4053_1551_1_958 g)) (ec4053_1551_1_78 g))))))) (ec4053_1551_1_1100 g)

theorem ec4053_1551_1_1102 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_531 (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_531 (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_425 ec4053_1551_1_487 (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_531 (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_425 ec4053_1551_1_487 (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g))) (@ec4053_1551_1_15 ec4053_1551_1_427 ec4053_1551_1_487 (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_425 _a (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g)) (@Nat.cast_ofNat.{0} Real (nat_lit 2) ec4053_1551_1_223 ec4053_1551_1_349))) (ec4053_1551_1_1101 g)

theorem ec4053_1551_1_1103 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_731 g)) (ec4053_1551_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_731 g)) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_531 (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_731 g)) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_531 (ec4053_1551_1_596 g))) (ec4053_1551_1_115 g))) (@ec4053_1551_1_15 (ec4053_1551_1_579 g) (ec4053_1551_1_596 g) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_531 _a)) (ec4053_1551_1_115 g)) (@Nat.cast_pow.{0} Real Real.semiring (ec4053_1551_1_344 g) (ec4053_1551_1_78 g)))) (ec4053_1551_1_1102 g)

theorem ec4053_1551_1_1104 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_587 g))) (ec4053_1551_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_587 g))) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_731 g)) (ec4053_1551_1_115 g)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_587 g))) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_731 g)) (ec4053_1551_1_115 g))) (@ec4053_1551_1_15 (ec4053_1551_1_295 (ec4053_1551_1_587 g)) (ec4053_1551_1_731 g) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (Real.log _a) (ec4053_1551_1_115 g)) (ec4053_1551_1_75 ec4053_1551_1_64 (ec4053_1551_1_506 g)))) (ec4053_1551_1_1103 g)

theorem ec4053_1551_1_1105 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_569 g))) (ec4053_1551_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_569 g))) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_587 g))) (ec4053_1551_1_115 g)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_569 g))) (ec4053_1551_1_115 g)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_587 g))) (ec4053_1551_1_115 g))) (@ec4053_1551_1_111 ec4053_1551_1_64 (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_165 _a (ec4053_1551_1_506 g)))) (ec4053_1551_1_115 g)) Fintype.card_bool)) (ec4053_1551_1_1104 g)

theorem ec4053_1551_1_1106 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_569 g))) (ec4053_1551_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @id.{0} (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_569 g))) (ec4053_1551_1_115 g)) (ec4053_1551_1_1105 g)

theorem ec4053_1551_1_1221 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_1115 g T) (ec4053_1551_1_1142 g T) → @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @ec4053_1551_1_36 (ec4053_1551_1_1129 g T) (ec4053_1551_1_1115 g T) (ec4053_1551_1_1142 g T) (ec4053_1551_1_1219 g T hT)

theorem ec4053_1551_1_1222 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ ec4053_1551_1_1221 g T hT (@Nat.le_mul_of_pos_left T (ec4053_1551_1_1115 g T) (ec4053_1551_1_1123 g T hT))

theorem ec4053_1551_1_1223 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T) → And (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @And.intro (@LE.le.{0} Nat instLENat (ec4053_1551_1_1129 g T) (ec4053_1551_1_1142 g T)) (@LE.le.{0} Real Real.instLE (Real.log (ec4053_1551_1_35 (ec4053_1551_1_1152 g T))) (ec4053_1551_1_1144 g T)) (ec4053_1551_1_1222 g T hT)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


