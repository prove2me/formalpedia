-- Prove2me | Definitions.hex_6a.hex_8e.Def_OAIQ844VE391
-- name    : OAIQ844VE391
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:37:38.310686+00:00
-- url     : https://prove2.me/theorems/6a8edd12-bb6e-5a3a-8713-8ef102170ddd
-- title:
--   Definitions bundle OAIQ844VE391 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 328 declarations of OpenAI's Lean: 328 theorems.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_ProbeCongruences`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeCongruences.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE378`, `OAIQ844VE380` and `OAIQ844VE381` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE397`.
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
import Mathlib.Analysis.MeanInequalities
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
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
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
import Mathlib.NumberTheory.Chebyshev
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_28.hex_26.Def_OAIQ844VE378
import Definitions.hex_a2.hex_89.Def_OAIQ844VE380
import Definitions.hex_ab.hex_f2.Def_OAIQ844VE381

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec24948_5651_1_1168 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec24948_5651_1_460) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec24948_5651_1_460 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec24948_5651_1_1166

theorem ec24948_5651_1_1171 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_306 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (ec24948_5651_1_293 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec24948_5651_1_1169 g)

theorem ec24948_5651_1_1174 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_89 T) (ec24948_5651_1_140 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_89 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_140 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec24948_5651_1_231 g T).2.2.2.2.2.2.2.2.2.2.1 ((ec24948_5651_1_231 g T).1 (ec24948_5651_1_574 T hT) (ec24948_5651_1_1173 g))

theorem ec24948_5651_1_1177 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_457 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_377 g) (ec24948_5651_1_457 g) ((ec24948_5651_1_362 g).2.1 ((ec24948_5651_1_258 g).1 (ec24948_5651_1_1172 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec24948_5651_1_457 g) (ec24948_5651_1_377 g) (ec24948_5651_1_753 g))

theorem ec24948_5651_1_1185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_306 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_306 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec24948_5651_1_349 g).2.2.2.2.2.2.2.2.2.2.1 (ec24948_5651_1_1184 g)

theorem ec24948_5651_1_1186 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_254 g T) (ec24948_5651_1_345 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec24948_5651_1_454 g T).1 (ec24948_5651_1_631 g T hT) ((ec24948_5651_1_327 g).2.1 (ec24948_5651_1_1183 g))

theorem ec24948_5651_1_1201 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) ec24948_5651_1_12 (ec24948_5651_1_509 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1041 g T ec24948_5651_1_12 (ec24948_5651_1_535 g T) (ec24948_5651_1_509 g T) (ec24948_5651_1_1196 g T)

theorem ec24948_5651_1_1202 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_555 (ec24948_5651_1_1144 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_555 (ec24948_5651_1_103 g) (ec24948_5651_1_1144 g T) (ec24948_5651_1_1151 g T)

theorem ec24948_5651_1_1203 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_103 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_555) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_555 (ec24948_5651_1_103 g) (ec24948_5651_1_1144 g T) (ec24948_5651_1_1151 g T)

theorem ec24948_5651_1_1208 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec24948_5651_1_433 g T) (ec24948_5651_1_408 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_433 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec24948_5651_1_408 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ (ec24948_5651_1_584 g T).2.2.2.2.2.2.2.2.2.2.1 (ec24948_5651_1_1206 g T hT)

theorem ec24948_5651_1_1213 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_545 (ec24948_5651_1_1142 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_545 ec24948_5651_1_85 (ec24948_5651_1_1142 g T) (ec24948_5651_1_1202 g T)

theorem ec24948_5651_1_1216 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_538 (ec24948_5651_1_1141 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_538 (ec24948_5651_1_168 g) (ec24948_5651_1_1141 g T) (ec24948_5651_1_1213 g T)

theorem ec24948_5651_1_1217 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) ec24948_5651_1_516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_388 ec24948_5651_1_516) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1079 g T ec24948_5651_1_388 ec24948_5651_1_516 Bool.true Bool.true (ec24948_5651_1_1071 g T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_613 g T) (nat_lit 0) ec24948_5651_1_369 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5651_1_1068 g T)) (ec24948_5651_1_1197 g T) (ec24948_5651_1_1206 g T hT))

theorem ec24948_5651_1_1218 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) ec24948_5651_1_515 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_401 ec24948_5651_1_515) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1074 g T ec24948_5651_1_401 ec24948_5651_1_515 Bool.true Bool.true (ec24948_5651_1_1077 g T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_613 g T) (nat_lit 0) ec24948_5651_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5651_1_1061 g T)) (ec24948_5651_1_1199 g T) (ec24948_5651_1_1206 g T hT))

theorem ec24948_5651_1_1219 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.mul (Nat.succ (nat_lit 3)) ec24948_5651_1_562) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1076 g T ec24948_5651_1_562 Bool.false (nat_lit 3) (ec24948_5651_1_1075 g T (ec24948_5651_1_563 g T) (ec24948_5651_1_681 g T) ec24948_5651_1_424 ec24948_5651_1_400 (ec24948_5651_1_1072 g T (ec24948_5651_1_548 g T) ec24948_5651_1_416 (nat_lit 2) (ec24948_5651_1_1063 g T ec24948_5651_1_208 (ec24948_5651_1_548 g T) (ec24948_5651_1_996 g T) (ec24948_5651_1_1162 g T))) (ec24948_5651_1_1064 g T ec24948_5651_1_196 (ec24948_5651_1_681 g T) (ec24948_5651_1_951 g T) (ec24948_5651_1_1181 g T)) (ec24948_5651_1_1189 g T))

theorem ec24948_5651_1_1221 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_809 g T) (ec24948_5651_1_795 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add ec24948_5651_1_397 ec24948_5651_1_466) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec24948_5651_1_1045 g T) (ec24948_5651_1_809 g T) (ec24948_5651_1_795 g T) ec24948_5651_1_397 ec24948_5651_1_466 (ec24948_5651_1_1044 g T ec24948_5651_1_205 (ec24948_5651_1_809 g T) (ec24948_5651_1_1003 g T) (ec24948_5651_1_1043 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_5651_1_1045 g T) (ec24948_5651_1_535 g T) (ec24948_5651_1_613 g T) ec24948_5651_1_299 ec24948_5651_1_336 (ec24948_5651_1_1042 g T ec24948_5651_1_12 (ec24948_5651_1_535 g T) (ec24948_5651_1_509 g T) (ec24948_5651_1_1196 g T)) (ec24948_5651_1_1195 g T))

theorem ec24948_5651_1_1222 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add ec24948_5651_1_397 ec24948_5651_1_466) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1221 g T (ec24948_5651_1_798 g T)

theorem ec24948_5651_1_1228 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) ec24948_5651_1_525 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add ec24948_5651_1_622 ec24948_5651_1_525) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1049 g T ec24948_5651_1_622 ec24948_5651_1_525 Bool.false Bool.false (ec24948_5651_1_1222 g T)

theorem ec24948_5651_1_1230 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_535 g T) (ec24948_5651_1_405 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_357 ec24948_5651_1_338) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1070 g T (ec24948_5651_1_535 g T) (ec24948_5651_1_405 g T) ec24948_5651_1_357 ec24948_5651_1_338 (ec24948_5651_1_1063 g T ec24948_5651_1_95 (ec24948_5651_1_535 g T) (ec24948_5651_1_667 g T) (ec24948_5651_1_1198 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec24948_5651_1_1061 g T) (ec24948_5651_1_383 g T) ec24948_5651_1_302 (nat_lit 3) (ec24948_5651_1_1064 g T (nat_lit 1) (ec24948_5651_1_383 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192)) (ec24948_5651_1_1209 g T)))

theorem ec24948_5651_1_1234 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_809 g T) (ec24948_5651_1_795 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_426 ec24948_5651_1_506) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1070 g T (ec24948_5651_1_809 g T) (ec24948_5651_1_795 g T) ec24948_5651_1_426 ec24948_5651_1_506 (ec24948_5651_1_1063 g T ec24948_5651_1_247 (ec24948_5651_1_809 g T) (ec24948_5651_1_1022 g T) (ec24948_5651_1_1059 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec24948_5651_1_1061 g T) (ec24948_5651_1_535 g T) (ec24948_5651_1_613 g T) ec24948_5651_1_358 ec24948_5651_1_371 (ec24948_5651_1_1064 g T ec24948_5651_1_95 (ec24948_5651_1_535 g T) (ec24948_5651_1_667 g T) (ec24948_5651_1_1198 g T)) (ec24948_5651_1_1199 g T))

theorem ec24948_5651_1_1237 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_426 ec24948_5651_1_506) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1234 g T (ec24948_5651_1_798 g T)

theorem ec24948_5651_1_1238 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.mul (Nat.succ (nat_lit 3)) ec24948_5651_1_672) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1076 g T ec24948_5651_1_672 Bool.false (nat_lit 3) (ec24948_5651_1_1237 g T)

theorem ec24948_5651_1_1243 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_529 (ec24948_5651_1_1140 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_529 (ec24948_5651_1_169 g T) (ec24948_5651_1_1140 g T) (ec24948_5651_1_1216 g T)

theorem ec24948_5651_1_1244 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_169 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_529) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_529 (ec24948_5651_1_169 g T) (ec24948_5651_1_1140 g T) (ec24948_5651_1_1216 g T)

theorem ec24948_5651_1_1245 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_169 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_529) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_529 (ec24948_5651_1_169 g T) (ec24948_5651_1_1140 g T) (ec24948_5651_1_1216 g T)

theorem ec24948_5651_1_1246 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) ec24948_5651_1_585 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_680 ec24948_5651_1_585) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1074 g T ec24948_5651_1_680 ec24948_5651_1_585 Bool.false Bool.false (ec24948_5651_1_1238 g T)

theorem ec24948_5651_1_1252 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_357 ec24948_5651_1_338) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1230 g T (ec24948_5651_1_1175 g T)

theorem ec24948_5651_1_1253 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.mul (Nat.succ (nat_lit 3)) ec24948_5651_1_488) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1076 g T ec24948_5651_1_488 Bool.false (nat_lit 3) (ec24948_5651_1_1252 g T)

theorem ec24948_5651_1_1257 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) ec24948_5651_1_534 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_502 ec24948_5651_1_534) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1074 g T ec24948_5651_1_502 ec24948_5651_1_534 Bool.false Bool.false (ec24948_5651_1_1253 g T)

theorem ec24948_5651_1_1259 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_669 g T) ec24948_5651_1_645 → @LE.le.{0} Real Real.instLE (ec24948_5651_1_169 g T) (ec24948_5651_1_669 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_784 ec24948_5651_1_645) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1154 g T (ec24948_5651_1_169 g T) (ec24948_5651_1_669 g T) ec24948_5651_1_784 ec24948_5651_1_645 (ec24948_5651_1_1244 g T)

theorem ec24948_5651_1_1267 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_365 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_522) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_522 (ec24948_5651_1_365 g) (ec24948_5651_1_1139 g T) (ec24948_5651_1_1243 g T)

theorem ec24948_5651_1_1268 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_365 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_522) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_522 (ec24948_5651_1_365 g) (ec24948_5651_1_1139 g T) (ec24948_5651_1_1243 g T)

theorem ec24948_5651_1_1269 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_522 (ec24948_5651_1_1139 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_522 (ec24948_5651_1_365 g) (ec24948_5651_1_1139 g T) (ec24948_5651_1_1243 g T)

theorem ec24948_5651_1_1287 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_168 g) (ec24948_5651_1_134 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_800 ec24948_5651_1_788) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T (ec24948_5651_1_134 g) (ec24948_5651_1_168 g) ec24948_5651_1_800 ec24948_5651_1_788 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec24948_5651_1_1149 g T) (ec24948_5651_1_103 g) ec24948_5651_1_800 (ec24948_5651_1_1203 g T)) (ec24948_5651_1_1152 g T ec24948_5651_1_538 (ec24948_5651_1_168 g) (ec24948_5651_1_1141 g T) (ec24948_5651_1_1213 g T))

theorem ec24948_5651_1_1288 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_800 ec24948_5651_1_788) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1287 g T (ec24948_5651_1_122 g)

theorem ec24948_5651_1_1289 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_334 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_507) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_507 (ec24948_5651_1_334 g) (ec24948_5651_1_1137 g T) (ec24948_5651_1_1269 g T)

theorem ec24948_5651_1_1290 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_334 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_507) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_507 (ec24948_5651_1_334 g) (ec24948_5651_1_1137 g T) (ec24948_5651_1_1269 g T)

theorem ec24948_5651_1_1291 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_507 (ec24948_5651_1_1137 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_507 (ec24948_5651_1_334 g) (ec24948_5651_1_1137 g T) (ec24948_5651_1_1269 g T)

theorem ec24948_5651_1_1297 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_967) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_967 Bool.false (nat_lit 15) (ec24948_5651_1_1288 g T)

theorem ec24948_5651_1_1298 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_79 g)) ec24948_5651_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_334 g) (ec24948_5651_1_79 g))) (Nat.add ec24948_5651_1_779 ec24948_5651_1_699) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1155 g T (ec24948_5651_1_334 g) (ec24948_5651_1_79 g) ec24948_5651_1_779 ec24948_5651_1_699 (ec24948_5651_1_1289 g T)

theorem ec24948_5651_1_1301 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add ec24948_5651_1_622 ec24948_5651_1_525) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1228 g T (ec24948_5651_1_1048 g T (ec24948_5651_1_563 g T) (ec24948_5651_1_681 g T) ec24948_5651_1_396 ec24948_5651_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5651_1_1045 g T) (ec24948_5651_1_548 g T) ec24948_5651_1_374 (nat_lit 2) (ec24948_5651_1_1044 g T ec24948_5651_1_192 (ec24948_5651_1_548 g T) (ec24948_5651_1_983 g T) (ec24948_5651_1_1146 g T))) (ec24948_5651_1_1042 g T ec24948_5651_1_163 (ec24948_5651_1_681 g T) (ec24948_5651_1_908 g T) (ec24948_5651_1_1179 g T)) (ec24948_5651_1_1189 g T))

theorem ec24948_5651_1_1305 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_76 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_496) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_496 (ec24948_5651_1_76 g) (ec24948_5651_1_1135 g T) (ec24948_5651_1_1291 g T)

theorem ec24948_5651_1_1306 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_496 (ec24948_5651_1_1135 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_496 (ec24948_5651_1_76 g) (ec24948_5651_1_1135 g T) (ec24948_5651_1_1291 g T)

theorem ec24948_5651_1_1307 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_76 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_496) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_496 (ec24948_5651_1_76 g) (ec24948_5651_1_1135 g T) (ec24948_5651_1_1291 g T)

theorem ec24948_5651_1_1311 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_970 ec24948_5651_1_957) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_970 ec24948_5651_1_957 Bool.false Bool.false (ec24948_5651_1_1297 g T)

theorem ec24948_5651_1_1317 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_673 ec24948_5651_1_566) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1239 g T (ec24948_5651_1_1078 g T (ec24948_5651_1_563 g T) (ec24948_5651_1_681 g T) ec24948_5651_1_428 ec24948_5651_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5651_1_1068 g T) (ec24948_5651_1_548 g T) ec24948_5651_1_412 (nat_lit 2) (ec24948_5651_1_1065 g T ec24948_5651_1_214 (ec24948_5651_1_548 g T) (ec24948_5651_1_997 g T) (ec24948_5651_1_1163 g T))) (ec24948_5651_1_1062 g T ec24948_5651_1_183 (ec24948_5651_1_681 g T) (ec24948_5651_1_953 g T) (ec24948_5651_1_1182 g T)) (ec24948_5651_1_1189 g T))

theorem ec24948_5651_1_1318 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_73 g) ec24948_5651_1_678 → @LE.le.{0} Real Real.instLE (ec24948_5651_1_76 g) (ec24948_5651_1_73 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_771 ec24948_5651_1_678) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1154 g T (ec24948_5651_1_76 g) (ec24948_5651_1_73 g) ec24948_5651_1_771 ec24948_5651_1_678 (ec24948_5651_1_1307 g T)

theorem ec24948_5651_1_1319 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_79 g) ec24948_5651_1_698 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_76 g) (ec24948_5651_1_79 g)) (Nat.add ec24948_5651_1_773 ec24948_5651_1_698) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1160 g T (ec24948_5651_1_76 g) (ec24948_5651_1_79 g) ec24948_5651_1_773 ec24948_5651_1_698 (ec24948_5651_1_1305 g T)

theorem ec24948_5651_1_1321 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_489 (ec24948_5651_1_1118 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_489 (ec24948_5651_1_390 g) (ec24948_5651_1_1118 g T) (ec24948_5651_1_1306 g T)

theorem ec24948_5651_1_1322 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_390 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_489) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_489 (ec24948_5651_1_390 g) (ec24948_5651_1_1118 g T) (ec24948_5651_1_1306 g T)

theorem ec24948_5651_1_1323 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_390 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_489) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_489 (ec24948_5651_1_390 g) (ec24948_5651_1_1118 g T) (ec24948_5651_1_1306 g T)

theorem ec24948_5651_1_1327 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_365 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec24948_5651_1_103 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_806 ec24948_5651_1_782) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec24948_5651_1_103 g)) (ec24948_5651_1_365 g) ec24948_5651_1_806 ec24948_5651_1_782 (ec24948_5651_1_1157 g T (ec24948_5651_1_103 g) ec24948_5651_1_796 (nat_lit 3) (ec24948_5651_1_1148 g T ec24948_5651_1_555 (ec24948_5651_1_103 g) (ec24948_5651_1_1144 g T) (ec24948_5651_1_1151 g T))) (ec24948_5651_1_1268 g T)

theorem ec24948_5651_1_1328 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_806 ec24948_5651_1_782) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1327 g T (ec24948_5651_1_258 g).2.1

theorem ec24948_5651_1_1329 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_680 ec24948_5651_1_585) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1246 g T (ec24948_5651_1_1219 g T)

theorem ec24948_5651_1_1332 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_502 ec24948_5651_1_534) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1257 g T (ec24948_5651_1_1076 g T ec24948_5651_1_521 Bool.false (nat_lit 7) (ec24948_5651_1_1075 g T (ec24948_5651_1_484 g T) (ec24948_5651_1_548 g T) ec24948_5651_1_329 ec24948_5651_1_413 (ec24948_5651_1_1063 g T ec24948_5651_1_1 (ec24948_5651_1_484 g T) (ec24948_5651_1_430 g T) (ec24948_5651_1_1205 g T)) (ec24948_5651_1_1064 g T ec24948_5651_1_208 (ec24948_5651_1_548 g T) (ec24948_5651_1_996 g T) (ec24948_5651_1_1162 g T)) (ec24948_5651_1_1017 g T)))

theorem ec24948_5651_1_1336 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) ec24948_5651_1_658 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_746 ec24948_5651_1_658) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1074 g T ec24948_5651_1_746 ec24948_5651_1_658 Bool.false Bool.true (ec24948_5651_1_1332 g T)

theorem ec24948_5651_1_1341 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_365 g)) ec24948_5651_1_781 → @Eq.{1} Real (ec24948_5651_1_390 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_365 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_759 ec24948_5651_1_781) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1156 g T (ec24948_5651_1_390 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_365 g)) ec24948_5651_1_759 ec24948_5651_1_781 (ec24948_5651_1_1323 g T)

theorem ec24948_5651_1_1342 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_966) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_966 Bool.false (nat_lit 15) (ec24948_5651_1_1328 g T)

theorem ec24948_5651_1_1347 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_420 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_476) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_476 (ec24948_5651_1_420 g) (ec24948_5651_1_1113 g T) (ec24948_5651_1_1321 g T)

theorem ec24948_5651_1_1348 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_476 (ec24948_5651_1_1113 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_476 (ec24948_5651_1_420 g) (ec24948_5651_1_1113 g T) (ec24948_5651_1_1321 g T)

theorem ec24948_5651_1_1349 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_420 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_476) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_476 (ec24948_5651_1_420 g) (ec24948_5651_1_1113 g T) (ec24948_5651_1_1321 g T)

theorem ec24948_5651_1_1361 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_463 (ec24948_5651_1_1108 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_463 (ec24948_5651_1_436 g T) (ec24948_5651_1_1108 g T) (ec24948_5651_1_1348 g T)

theorem ec24948_5651_1_1362 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_436 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_463) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_463 (ec24948_5651_1_436 g T) (ec24948_5651_1_1108 g T) (ec24948_5651_1_1348 g T)

theorem ec24948_5651_1_1363 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_436 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_463) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_463 (ec24948_5651_1_436 g T) (ec24948_5651_1_1108 g T) (ec24948_5651_1_1348 g T)

theorem ec24948_5651_1_1375 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_420 g)) ec24948_5651_1_754 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_436 g T) (ec24948_5651_1_420 g))) (Nat.add ec24948_5651_1_748 ec24948_5651_1_754) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1155 g T (ec24948_5651_1_436 g T) (ec24948_5651_1_420 g) ec24948_5651_1_748 ec24948_5651_1_754 (ec24948_5651_1_1362 g T)

theorem ec24948_5651_1_1379 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_623 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_453) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_453 (ec24948_5651_1_623 g T) (ec24948_5651_1_1096 g T) (ec24948_5651_1_1361 g T)

theorem ec24948_5651_1_1380 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_623 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_453) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_453 (ec24948_5651_1_623 g T) (ec24948_5651_1_1096 g T) (ec24948_5651_1_1361 g T)

theorem ec24948_5651_1_1381 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_453 (ec24948_5651_1_1096 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_453 (ec24948_5651_1_623 g T) (ec24948_5651_1_1096 g T) (ec24948_5651_1_1361 g T)

theorem ec24948_5651_1_1394 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_407 g T) ec24948_5651_1_373) ec24948_5651_1_819 → @LE.le.{0} Real Real.instLE (ec24948_5651_1_623 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_407 g T) ec24948_5651_1_373) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_742 ec24948_5651_1_819) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1154 g T (ec24948_5651_1_623 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_407 g T) ec24948_5651_1_373) ec24948_5651_1_742 ec24948_5651_1_819 (ec24948_5651_1_1380 g T)

theorem ec24948_5651_1_1399 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_445) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_445 ec24948_5651_1_80 (ec24948_5651_1_1092 g T) (ec24948_5651_1_1381 g T)

theorem ec24948_5651_1_1400 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_445 (ec24948_5651_1_1092 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_445 ec24948_5651_1_80 (ec24948_5651_1_1092 g T) (ec24948_5651_1_1381 g T)

theorem ec24948_5651_1_1401 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) ec24948_5651_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_445) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_445 ec24948_5651_1_80 (ec24948_5651_1_1092 g T) (ec24948_5651_1_1381 g T)

theorem ec24948_5651_1_1406 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_5651_1_80)) (Nat.mul (nat_lit 10) ec24948_5651_1_736) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1157 g T ec24948_5651_1_80 ec24948_5651_1_736 (nat_lit 10) (ec24948_5651_1_1399 g T)

theorem ec24948_5651_1_1407 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec24948_5651_1_80) (Nat.mul (nat_lit 256) ec24948_5651_1_734) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1158 g T ec24948_5651_1_80 ec24948_5651_1_734 (nat_lit 256) (ec24948_5651_1_1401 g T)

theorem ec24948_5651_1_1410 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_77) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_437) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_437 ec24948_5651_1_77 (ec24948_5651_1_1089 g T) (ec24948_5651_1_1400 g T)

theorem ec24948_5651_1_1411 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_437 (ec24948_5651_1_1089 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_437 ec24948_5651_1_77 (ec24948_5651_1_1089 g T) (ec24948_5651_1_1400 g T)

theorem ec24948_5651_1_1412 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) ec24948_5651_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_437) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_437 ec24948_5651_1_77 (ec24948_5651_1_1089 g T) (ec24948_5651_1_1400 g T)

theorem ec24948_5651_1_1417 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) ec24948_5651_1_87 ec24948_5651_1_719 → @Eq.{1} Real ec24948_5651_1_87 ec24948_5651_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_744 ec24948_5651_1_719) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T ec24948_5651_1_136 ec24948_5651_1_87 ec24948_5651_1_744 ec24948_5651_1_719 (ec24948_5651_1_1406 g T)

theorem ec24948_5651_1_1418 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24948_5651_1_77)) (Nat.mul (nat_lit 2) ec24948_5651_1_726) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1165 g T (nat_lit 2) (ec24948_5651_1_1410 g T)

theorem ec24948_5651_1_1419 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec24948_5651_1_77)) (Nat.mul (nat_lit 10) ec24948_5651_1_726) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1165 g T (nat_lit 10) (ec24948_5651_1_1410 g T)

theorem ec24948_5651_1_1421 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_421) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_421 ec24948_5651_1_87 (ec24948_5651_1_1085 g T) (ec24948_5651_1_1411 g T)

theorem ec24948_5651_1_1422 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_421 (ec24948_5651_1_1085 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_421 ec24948_5651_1_87 (ec24948_5651_1_1085 g T) (ec24948_5651_1_1411 g T)

theorem ec24948_5651_1_1423 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) ec24948_5651_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_421) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_421 ec24948_5651_1_87 (ec24948_5651_1_1085 g T) (ec24948_5651_1_1411 g T)

theorem ec24948_5651_1_1425 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_87) ec24948_5651_1_721 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24948_5651_1_124 ec24948_5651_1_87)) (Nat.add ec24948_5651_1_732 ec24948_5651_1_721) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1155 g T ec24948_5651_1_124 ec24948_5651_1_87 ec24948_5651_1_732 ec24948_5651_1_721 (ec24948_5651_1_1419 g T)

theorem ec24948_5651_1_1426 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) ec24948_5651_1_85 ec24948_5651_1_793 → @Eq.{1} Real ec24948_5651_1_85 ec24948_5651_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_735 ec24948_5651_1_793) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T ec24948_5651_1_139 ec24948_5651_1_85 ec24948_5651_1_735 ec24948_5651_1_793 (ec24948_5651_1_1418 g T)

theorem ec24948_5651_1_1428 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_471 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_411) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_411 (ec24948_5651_1_471 g) (ec24948_5651_1_1058 g T) (ec24948_5651_1_1422 g T)

theorem ec24948_5651_1_1429 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_411 (ec24948_5651_1_1058 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_411 (ec24948_5651_1_471 g) (ec24948_5651_1_1058 g T) (ec24948_5651_1_1422 g T)

theorem ec24948_5651_1_1430 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_471 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_411) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_411 (ec24948_5651_1_471 g) (ec24948_5651_1_1058 g T) (ec24948_5651_1_1422 g T)

theorem ec24948_5651_1_1435 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_652 ec24948_5651_1_644) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1427 g T (ec24948_5651_1_1168 g)

theorem ec24948_5651_1_1438 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) ec24948_5651_1_77 ec24948_5651_1_727 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_471 g) ec24948_5651_1_77) (Nat.add ec24948_5651_1_716 ec24948_5651_1_727) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1160 g T (ec24948_5651_1_471 g) ec24948_5651_1_77 ec24948_5651_1_716 ec24948_5651_1_727 (ec24948_5651_1_1430 g T)

theorem ec24948_5651_1_1439 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_390 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_365 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_759 ec24948_5651_1_781) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1341 g T (ec24948_5651_1_1267 g T)

theorem ec24948_5651_1_1440 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_759 ec24948_5651_1_781) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1439 g T (ec24948_5651_1_362 g).1

theorem ec24948_5651_1_1441 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_390 g) ec24948_5651_1_762 → @Eq.{1} Real (ec24948_5651_1_471 g) (ec24948_5651_1_390 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_717 ec24948_5651_1_762) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1156 g T (ec24948_5651_1_471 g) (ec24948_5651_1_390 g) ec24948_5651_1_717 ec24948_5651_1_762 (ec24948_5651_1_1428 g T)

theorem ec24948_5651_1_1442 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) ec24948_5651_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_389) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_389 ec24948_5651_1_90 (ec24948_5651_1_1040 g T) (ec24948_5651_1_1429 g T)

theorem ec24948_5651_1_1443 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_389 (ec24948_5651_1_1040 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_389 ec24948_5651_1_90 (ec24948_5651_1_1040 g T) (ec24948_5651_1_1429 g T)

theorem ec24948_5651_1_1444 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_389) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_389 ec24948_5651_1_90 (ec24948_5651_1_1040 g T) (ec24948_5651_1_1429 g T)

theorem ec24948_5651_1_1445 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_846) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_846 Bool.false (nat_lit 127) (ec24948_5651_1_1435 g T)

theorem ec24948_5651_1_1452 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_956) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_956 Bool.false (nat_lit 15) (ec24948_5651_1_1440 g T)

theorem ec24948_5651_1_1453 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_963 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_856 ec24948_5651_1_963) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_856 ec24948_5651_1_963 Bool.false Bool.false (ec24948_5651_1_1445 g T)

theorem ec24948_5651_1_1454 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) ec24948_5651_1_472 ec24948_5651_1_684 → @Eq.{1} Real ec24948_5651_1_472 ec24948_5651_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_706 ec24948_5651_1_684) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T ec24948_5651_1_90 ec24948_5651_1_472 ec24948_5651_1_706 ec24948_5651_1_684 (ec24948_5651_1_1444 g T)

theorem ec24948_5651_1_1455 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_79 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_380) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_380 (ec24948_5651_1_79 g) (ec24948_5651_1_1034 g T) (ec24948_5651_1_1443 g T)

theorem ec24948_5651_1_1456 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_380 (ec24948_5651_1_1034 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_380 (ec24948_5651_1_79 g) (ec24948_5651_1_1034 g T) (ec24948_5651_1_1443 g T)

theorem ec24948_5651_1_1457 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_79 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_380) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_380 (ec24948_5651_1_79 g) (ec24948_5651_1_1034 g T) (ec24948_5651_1_1443 g T)

theorem ec24948_5651_1_1461 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_968 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_958 ec24948_5651_1_968) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_958 ec24948_5651_1_968 Bool.false Bool.false (ec24948_5651_1_1452 g T)

theorem ec24948_5651_1_1463 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_351 (ec24948_5651_1_1026 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_351 ec24948_5651_1_472 (ec24948_5651_1_1026 g T) (ec24948_5651_1_1456 g T)

theorem ec24948_5651_1_1464 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_351) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_351 ec24948_5651_1_472 (ec24948_5651_1_1026 g T) (ec24948_5651_1_1456 g T)

theorem ec24948_5651_1_1465 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) ec24948_5651_1_472 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_351) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_351 ec24948_5651_1_472 (ec24948_5651_1_1026 g T) (ec24948_5651_1_1456 g T)

theorem ec24948_5651_1_1466 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_85 ec24948_5651_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_735 ec24948_5651_1_793) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1426 g T (ec24948_5651_1_1152 g T ec24948_5651_1_545 ec24948_5651_1_85 (ec24948_5651_1_1142 g T) (ec24948_5651_1_1202 g T))

theorem ec24948_5651_1_1467 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_735 ec24948_5651_1_793) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1466 g T ec24948_5651_1_170

theorem ec24948_5651_1_1469 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_73 g) ec24948_5651_1_678 → @LE.le.{0} Real Real.instLE ec24948_5651_1_472 (ec24948_5651_1_73 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_682 ec24948_5651_1_678) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1154 g T ec24948_5651_1_472 (ec24948_5651_1_73 g) ec24948_5651_1_682 ec24948_5651_1_678 (ec24948_5651_1_1464 g T)

theorem ec24948_5651_1_1470 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_315 (ec24948_5651_1_1020 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_315 (ec24948_5651_1_73 g) (ec24948_5651_1_1020 g T) (ec24948_5651_1_1463 g T)

theorem ec24948_5651_1_1471 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_73 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_315) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_315 (ec24948_5651_1_73 g) (ec24948_5651_1_1020 g T) (ec24948_5651_1_1463 g T)

theorem ec24948_5651_1_1472 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_73 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_315) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_315 (ec24948_5651_1_73 g) (ec24948_5651_1_1020 g T) (ec24948_5651_1_1463 g T)

theorem ec24948_5651_1_1474 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_955) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_955 Bool.false (nat_lit 15) (ec24948_5651_1_1467 g T)

theorem ec24948_5651_1_1475 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec24948_5651_1_73 g))) (Nat.mul (nat_lit 4) ec24948_5651_1_676) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1157 g T (ec24948_5651_1_73 g) ec24948_5651_1_676 (nat_lit 4) (ec24948_5651_1_1471 g T)

theorem ec24948_5651_1_1476 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_85) ec24948_5651_1_794 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_73 g) ec24948_5651_1_85)) (Nat.add ec24948_5651_1_676 ec24948_5651_1_794) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1155 g T (ec24948_5651_1_73 g) ec24948_5651_1_85 ec24948_5651_1_676 ec24948_5651_1_794 (ec24948_5651_1_1471 g T)

theorem ec24948_5651_1_1477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_353 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_298) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_298 (ec24948_5651_1_353 g) (ec24948_5651_1_1001 g T) (ec24948_5651_1_1470 g T)

theorem ec24948_5651_1_1478 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_353 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_298) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_298 (ec24948_5651_1_353 g) (ec24948_5651_1_1001 g T) (ec24948_5651_1_1470 g T)

theorem ec24948_5651_1_1479 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_298 (ec24948_5651_1_1001 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_298 (ec24948_5651_1_353 g) (ec24948_5651_1_1001 g T) (ec24948_5651_1_1470 g T)

theorem ec24948_5651_1_1482 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_353 g) ec24948_5651_1_671 → @Eq.{1} Real (ec24948_5651_1_353 g) (ec24948_5651_1_143 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_685 ec24948_5651_1_671) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T (ec24948_5651_1_143 g) (ec24948_5651_1_353 g) ec24948_5651_1_685 ec24948_5651_1_671 (ec24948_5651_1_1475 g T)

theorem ec24948_5651_1_1483 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_103 g) ec24948_5651_1_800 → @Eq.{1} Real (ec24948_5651_1_103 g) (ec24948_5651_1_353 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_670 ec24948_5651_1_800) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T (ec24948_5651_1_353 g) (ec24948_5651_1_103 g) ec24948_5651_1_670 ec24948_5651_1_800 (ec24948_5651_1_1477 g T)

theorem ec24948_5651_1_1484 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_284 (ec24948_5651_1_994 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_284 (ec24948_5651_1_123 T) (ec24948_5651_1_994 g T) (ec24948_5651_1_1479 g T)

theorem ec24948_5651_1_1485 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_123 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_284) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_284 (ec24948_5651_1_123 T) (ec24948_5651_1_994 g T) (ec24948_5651_1_1479 g T)

theorem ec24948_5651_1_1486 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_123 T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_284) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_284 (ec24948_5651_1_123 T) (ec24948_5651_1_994 g T) (ec24948_5651_1_1479 g T)

theorem ec24948_5651_1_1487 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_168 g)) ec24948_5651_1_789 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_123 T) (ec24948_5651_1_168 g))) (Nat.add ec24948_5651_1_666 ec24948_5651_1_789) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1155 g T (ec24948_5651_1_123 T) (ec24948_5651_1_168 g) ec24948_5651_1_666 ec24948_5651_1_789 (ec24948_5651_1_1485 g T)

theorem ec24948_5651_1_1488 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_621 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_252 (ec24948_5651_1_621 g) (ec24948_5651_1_959 g T) (ec24948_5651_1_1484 g T)

theorem ec24948_5651_1_1489 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_252 (ec24948_5651_1_959 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_252 (ec24948_5651_1_621 g) (ec24948_5651_1_959 g T) (ec24948_5651_1_1484 g T)

theorem ec24948_5651_1_1490 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_621 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_252) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_252 (ec24948_5651_1_621 g) (ec24948_5651_1_959 g T) (ec24948_5651_1_1484 g T)

theorem ec24948_5651_1_1491 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_669 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_217) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_217 (ec24948_5651_1_669 g T) (ec24948_5651_1_811 g T) (ec24948_5651_1_1489 g T)

theorem ec24948_5651_1_1492 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_669 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_217) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_217 (ec24948_5651_1_669 g T) (ec24948_5651_1_811 g T) (ec24948_5651_1_1489 g T)

theorem ec24948_5651_1_1493 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_217 (ec24948_5651_1_811 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_217 (ec24948_5651_1_669 g T) (ec24948_5651_1_811 g T) (ec24948_5651_1_1489 g T)

theorem ec24948_5651_1_1494 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_123 T) ec24948_5651_1_662 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_621 g) (ec24948_5651_1_123 T)) (Nat.add ec24948_5651_1_656 ec24948_5651_1_662) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1160 g T (ec24948_5651_1_621 g) (ec24948_5651_1_123 T) ec24948_5651_1_656 ec24948_5651_1_662 (ec24948_5651_1_1490 g T)

theorem ec24948_5651_1_1495 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_471 g) ec24948_5651_1_77) ec24948_5651_1_916 → @Eq.{1} Real (ec24948_5651_1_621 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_471 g) ec24948_5651_1_77) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_655 ec24948_5651_1_916) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1156 g T (ec24948_5651_1_621 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_471 g) ec24948_5651_1_77) ec24948_5651_1_655 ec24948_5651_1_916 (ec24948_5651_1_1488 g T)

theorem ec24948_5651_1_1497 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_103 g) (ec24948_5651_1_353 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_670 ec24948_5651_1_800) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1483 g T (ec24948_5651_1_1203 g T)

theorem ec24948_5651_1_1498 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_670 ec24948_5651_1_800) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1497 g T (ec24948_5651_1_403 g)

theorem ec24948_5651_1_1500 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_180 (ec24948_5651_1_738 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_180 (ec24948_5651_1_333 g T) (ec24948_5651_1_738 g T) (ec24948_5651_1_1493 g T)

theorem ec24948_5651_1_1501 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_333 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_180) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_180 (ec24948_5651_1_333 g T) (ec24948_5651_1_738 g T) (ec24948_5651_1_1493 g T)

theorem ec24948_5651_1_1502 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_333 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_180) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_180 (ec24948_5651_1_333 g T) (ec24948_5651_1_738 g T) (ec24948_5651_1_1493 g T)

theorem ec24948_5651_1_1503 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_436 g T) (ec24948_5651_1_420 g))) (Nat.add ec24948_5651_1_748 ec24948_5651_1_754) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1375 g T (ec24948_5651_1_1347 g T)

theorem ec24948_5651_1_1504 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_73 g) ec24948_5651_1_85)) (Nat.add ec24948_5651_1_676 ec24948_5651_1_794) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1476 g T (ec24948_5651_1_1148 g T ec24948_5651_1_545 ec24948_5651_1_85 (ec24948_5651_1_1142 g T) (ec24948_5651_1_1202 g T))

theorem ec24948_5651_1_1505 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_621 g) (ec24948_5651_1_123 T)) ec24948_5651_1_859 → @Eq.{1} Real (ec24948_5651_1_669 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_621 g) (ec24948_5651_1_123 T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_643 ec24948_5651_1_859) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1156 g T (ec24948_5651_1_669 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_621 g) (ec24948_5651_1_123 T)) ec24948_5651_1_643 ec24948_5651_1_859 (ec24948_5651_1_1491 g T)

theorem ec24948_5651_1_1507 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 31)) ec24948_5651_1_938) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_938 Bool.false (nat_lit 31) (ec24948_5651_1_1498 g T)

theorem ec24948_5651_1_1508 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_618 ec24948_5651_1_867) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1499 g T (ec24948_5651_1_1171 g)

theorem ec24948_5651_1_1513 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_248 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_144) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_144 (ec24948_5651_1_248 g) (ec24948_5651_1_648 g T) (ec24948_5651_1_1500 g T)

theorem ec24948_5651_1_1514 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_144 (ec24948_5651_1_648 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_144 (ec24948_5651_1_248 g) (ec24948_5651_1_648 g T) (ec24948_5651_1_1500 g T)

theorem ec24948_5651_1_1515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_248 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_144) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_144 (ec24948_5651_1_248 g) (ec24948_5651_1_648 g T) (ec24948_5651_1_1500 g T)

theorem ec24948_5651_1_1516 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_436 g T) ec24948_5651_1_747 → @Eq.{1} Real (ec24948_5651_1_436 g T) (ec24948_5651_1_333 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_634 ec24948_5651_1_747) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T (ec24948_5651_1_333 g T) (ec24948_5651_1_436 g T) ec24948_5651_1_634 ec24948_5651_1_747 (ec24948_5651_1_1502 g T)

theorem ec24948_5651_1_1517 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_623 g T) ec24948_5651_1_745 → @Eq.{1} Real (ec24948_5651_1_623 g T) (ec24948_5651_1_605 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_941 ec24948_5651_1_745) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T (ec24948_5651_1_605 g T) (ec24948_5651_1_623 g T) ec24948_5651_1_941 ec24948_5651_1_745 (ec24948_5651_1_1503 g T)

theorem ec24948_5651_1_1518 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_334 g) ec24948_5651_1_775 → @Eq.{1} Real (ec24948_5651_1_334 g) (ec24948_5651_1_186 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_937 ec24948_5651_1_775) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T (ec24948_5651_1_186 g) (ec24948_5651_1_334 g) ec24948_5651_1_937 ec24948_5651_1_775 (ec24948_5651_1_1504 g T)

theorem ec24948_5651_1_1519 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_961) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_961 Bool.false (nat_lit 127) (ec24948_5651_1_1508 g T)

theorem ec24948_5651_1_1522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec24948_5651_1_407 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_120) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_120 (ec24948_5651_1_407 g T) ec24948_5651_1_468 (ec24948_5651_1_1514 g T)

theorem ec24948_5651_1_1523 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (ec24948_5651_1_407 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_120) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_120 (ec24948_5651_1_407 g T) ec24948_5651_1_468 (ec24948_5651_1_1514 g T)

theorem ec24948_5651_1_1524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_120 ec24948_5651_1_468 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_120 (ec24948_5651_1_407 g T) ec24948_5651_1_468 (ec24948_5651_1_1514 g T)

theorem ec24948_5651_1_1525 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_169 g T) ec24948_5651_1_783 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_248 g) (ec24948_5651_1_169 g T)) (Nat.add ec24948_5651_1_628 ec24948_5651_1_783) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1160 g T (ec24948_5651_1_248 g) (ec24948_5651_1_169 g T) ec24948_5651_1_628 ec24948_5651_1_783 (ec24948_5651_1_1515 g T)

theorem ec24948_5651_1_1526 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_76 g) (ec24948_5651_1_79 g)) ec24948_5651_1_929 → @Eq.{1} Real (ec24948_5651_1_248 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_76 g) (ec24948_5651_1_79 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_627 ec24948_5651_1_929) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1156 g T (ec24948_5651_1_248 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_76 g) (ec24948_5651_1_79 g)) ec24948_5651_1_627 ec24948_5651_1_929 (ec24948_5651_1_1513 g T)

theorem ec24948_5651_1_1527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) ec24948_5651_1_18 ec24948_5651_1_210 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1150 g T ec24948_5651_1_18 ec24948_5651_1_347 ec24948_5651_1_210 (ec24948_5651_1_1524 g T)

theorem ec24948_5651_1_1528 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_347) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 ec24948_5651_1_18) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T ec24948_5651_1_18 ec24948_5651_1_347 ec24948_5651_1_210 (ec24948_5651_1_1524 g T)

theorem ec24948_5651_1_1529 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) ec24948_5651_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 ec24948_5651_1_18) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T ec24948_5651_1_18 ec24948_5651_1_347 ec24948_5651_1_210 (ec24948_5651_1_1524 g T)

theorem ec24948_5651_1_1530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) ec24948_5651_1_373 ec24948_5651_1_620 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_407 g T) ec24948_5651_1_373) (Nat.add ec24948_5651_1_619 ec24948_5651_1_620) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1160 g T (ec24948_5651_1_407 g T) ec24948_5651_1_373 ec24948_5651_1_619 ec24948_5651_1_620 (ec24948_5651_1_1523 g T)

theorem ec24948_5651_1_1531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_248 g) (ec24948_5651_1_169 g T)) ec24948_5651_1_912 → @Eq.{1} Real (ec24948_5651_1_407 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_248 g) (ec24948_5651_1_169 g T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_614 ec24948_5651_1_912) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1156 g T (ec24948_5651_1_407 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_248 g) (ec24948_5651_1_169 g T)) ec24948_5651_1_614 ec24948_5651_1_912 (ec24948_5651_1_1522 g T)

theorem ec24948_5651_1_1533 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) ec24948_5651_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_5651_1_583 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1152 g T (nat_lit 1) ec24948_5651_1_131 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47952)) (ec24948_5651_1_1527 g T)

theorem ec24948_5651_1_1534 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5651_1_131) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_5651_1_583 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1148 g T (nat_lit 1) ec24948_5651_1_131 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47952)) (ec24948_5651_1_1527 g T)

theorem ec24948_5651_1_1535 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec24948_5651_1_347)) (Nat.mul (nat_lit 594) ec24948_5651_1_612) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1157 g T ec24948_5651_1_347 ec24948_5651_1_612 (nat_lit 594) (ec24948_5651_1_1528 g T)

theorem ec24948_5651_1_1536 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24948_5651_1_347) (Nat.mul (nat_lit 2) ec24948_5651_1_607) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1158 g T ec24948_5651_1_347 ec24948_5651_1_607 (nat_lit 2) (ec24948_5651_1_1529 g T)

theorem ec24948_5651_1_1537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) ec24948_5651_1_77 ec24948_5651_1_727 → @Eq.{1} Real ec24948_5651_1_77 ec24948_5651_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_612 ec24948_5651_1_727) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T ec24948_5651_1_347 ec24948_5651_1_77 ec24948_5651_1_612 ec24948_5651_1_727 (ec24948_5651_1_1528 g T)

theorem ec24948_5651_1_1538 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_123 T) (ec24948_5651_1_168 g))) (Nat.add ec24948_5651_1_666 ec24948_5651_1_789) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1487 g T (ec24948_5651_1_1148 g T ec24948_5651_1_538 (ec24948_5651_1_168 g) (ec24948_5651_1_1141 g T) (ec24948_5651_1_1213 g T))

theorem ec24948_5651_1_1540 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_334 g) (ec24948_5651_1_79 g))) (Nat.add ec24948_5651_1_779 ec24948_5651_1_699) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1298 g T (ec24948_5651_1_1457 g T)

theorem ec24948_5651_1_1541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) ec24948_5651_1_347 ec24948_5651_1_607 → @Eq.{1} Real ec24948_5651_1_347 ec24948_5651_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_594 ec24948_5651_1_607) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T ec24948_5651_1_131 ec24948_5651_1_347 ec24948_5651_1_594 ec24948_5651_1_607 (ec24948_5651_1_1534 g T)

theorem ec24948_5651_1_1542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) ec24948_5651_1_128 ec24948_5651_1_743 → @LE.le.{0} Real Real.instLE ec24948_5651_1_376 ec24948_5651_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_616 ec24948_5651_1_743) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1154 g T ec24948_5651_1_376 ec24948_5651_1_128 ec24948_5651_1_616 ec24948_5651_1_743 (ec24948_5651_1_1535 g T)

theorem ec24948_5651_1_1543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_471 g) (ec24948_5651_1_390 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_717 ec24948_5651_1_762) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1441 g T (ec24948_5651_1_1322 g T)

theorem ec24948_5651_1_1544 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_333 g T) ec24948_5651_1_639 → @Eq.{1} Real (ec24948_5651_1_333 g T) (ec24948_5651_1_281 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_930 ec24948_5651_1_639) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T (ec24948_5651_1_281 g T) (ec24948_5651_1_333 g T) ec24948_5651_1_930 ec24948_5651_1_639 (ec24948_5651_1_1538 g T)

theorem ec24948_5651_1_1545 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_717 ec24948_5651_1_762) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1543 g T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec24948_5651_1_457 g) (ec24948_5651_1_377 g) (ec24948_5651_1_753 g))

theorem ec24948_5651_1_1546 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (ec24948_5651_1_420 g) ec24948_5651_1_755 → @Eq.{1} Real (ec24948_5651_1_420 g) (ec24948_5651_1_382 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_932 ec24948_5651_1_755) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T (ec24948_5651_1_382 g) (ec24948_5651_1_420 g) ec24948_5651_1_932 ec24948_5651_1_755 (ec24948_5651_1_1540 g T)

theorem ec24948_5651_1_1548 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5651_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add (nat_lit 0) ec24948_5651_1_596) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5651_1_1149 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec24948_5651_1_131 (nat_lit 0) ec24948_5651_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5651_1_1149 g T)) (ec24948_5651_1_1533 g T)

theorem ec24948_5651_1_1549 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add (nat_lit 0) ec24948_5651_1_596) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1548 g T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec24948_5651_1_1551 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_76 g) (ec24948_5651_1_79 g)) (Nat.add ec24948_5651_1_773 ec24948_5651_1_698) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1319 g T (ec24948_5651_1_1455 g T)

theorem ec24948_5651_1_1552 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_933) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_933 Bool.false (nat_lit 15) (ec24948_5651_1_1545 g T)

theorem ec24948_5651_1_1555 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 4233)) ec24948_5651_1_610) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_610 Bool.true (nat_lit 4233) (ec24948_5651_1_1549 g T)

theorem ec24948_5651_1_1557 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_592 ec24948_5651_1_838) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1554 g T (ec24948_5651_1_1174 g T hT)

theorem ec24948_5651_1_1559 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_940 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_624 ec24948_5651_1_940) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_624 ec24948_5651_1_940 Bool.true Bool.false (ec24948_5651_1_1555 g T)

theorem ec24948_5651_1_1560 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec24948_5651_1_169 g T) (ec24948_5651_1_669 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_784 ec24948_5651_1_645) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1259 g T (ec24948_5651_1_1492 g T)

theorem ec24948_5651_1_1562 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_970 ec24948_5651_1_957) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1311 g T (ec24948_5651_1_1474 g T)

theorem ec24948_5651_1_1565 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_949) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_949 Bool.false (nat_lit 63) (ec24948_5651_1_1557 g T hT)

theorem ec24948_5651_1_1566 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec24948_5651_1_76 g) (ec24948_5651_1_73 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_771 ec24948_5651_1_678) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1318 g T (ec24948_5651_1_1472 g T)

theorem ec24948_5651_1_1567 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_958 ec24948_5651_1_968) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1461 g T (ec24948_5651_1_1342 g T)

theorem ec24948_5651_1_1569 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_894 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_952 ec24948_5651_1_894) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_952 ec24948_5651_1_894 Bool.false Bool.false (ec24948_5651_1_1565 g T hT)

theorem ec24948_5651_1_1570 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_826 ec24948_5651_1_629) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1558 g T ((ec24948_5651_1_454 g T).2.2.2.2.2.2.2.2.2.2.1 (ec24948_5651_1_1186 g T hT))

theorem ec24948_5651_1_1571 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1013 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1033 ec24948_5651_1_1013) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_1033 ec24948_5651_1_1013 Bool.false Bool.false (ec24948_5651_1_1562 g T)

theorem ec24948_5651_1_1573 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_559 ec24948_5651_1_837) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1561 g T (ec24948_5651_1_1185 g)

theorem ec24948_5651_1_1574 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_248 g) (ec24948_5651_1_169 g T)) (Nat.add ec24948_5651_1_628 ec24948_5651_1_783) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1525 g T (ec24948_5651_1_1245 g T)

theorem ec24948_5651_1_1575 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_945) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_945 Bool.false (nat_lit 63) (ec24948_5651_1_1570 g T hT)

theorem ec24948_5651_1_1576 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_942) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_942 Bool.false (nat_lit 63) (ec24948_5651_1_1573 g T)

theorem ec24948_5651_1_1577 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_87 ec24948_5651_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_744 ec24948_5651_1_719) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1417 g T (ec24948_5651_1_1423 g T)

theorem ec24948_5651_1_1578 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_744 ec24948_5651_1_719) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1577 g T ec24948_5651_1_167

theorem ec24948_5651_1_1579 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_1024 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_950 ec24948_5651_1_1024) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_950 ec24948_5651_1_1024 Bool.false Bool.false (ec24948_5651_1_1575 g T hT)

theorem ec24948_5651_1_1580 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_926) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_926 Bool.false (nat_lit 127) (ec24948_5651_1_1578 g T)

theorem ec24948_5651_1_1581 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec24948_5651_1_124 ec24948_5651_1_87)) (Nat.add ec24948_5651_1_732 ec24948_5651_1_721) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1425 g T (ec24948_5651_1_1421 g T)

theorem ec24948_5651_1_1582 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_471 g) ec24948_5651_1_77) (Nat.add ec24948_5651_1_716 ec24948_5651_1_727) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1438 g T (ec24948_5651_1_1412 g T)

theorem ec24948_5651_1_1584 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_334 g) (ec24948_5651_1_186 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_937 ec24948_5651_1_775) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1518 g T (ec24948_5651_1_1290 g T)

theorem ec24948_5651_1_1585 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_888 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_931 ec24948_5651_1_888) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_931 ec24948_5651_1_888 Bool.false Bool.false (ec24948_5651_1_1580 g T)

theorem ec24948_5651_1_1586 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) ec24948_5651_1_90 ec24948_5651_1_704 → @Eq.{1} Real ec24948_5651_1_90 ec24948_5651_1_218 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_924 ec24948_5651_1_704) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1159 g T ec24948_5651_1_218 ec24948_5651_1_90 ec24948_5651_1_924 ec24948_5651_1_704 (ec24948_5651_1_1581 g T)

theorem ec24948_5651_1_1588 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_937 ec24948_5651_1_775) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1584 g T (ec24948_5651_1_1171 g)

theorem ec24948_5651_1_1590 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_999) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_999 Bool.false (nat_lit 15) (ec24948_5651_1_1588 g T)

theorem ec24948_5651_1_1593 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_436 g T) (ec24948_5651_1_333 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_634 ec24948_5651_1_747) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1516 g T (ec24948_5651_1_1363 g T)

theorem ec24948_5651_1_1594 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_634 ec24948_5651_1_747) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1593 g T (ec24948_5651_1_1109 g T)

theorem ec24948_5651_1_1595 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_472 ec24948_5651_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_706 ec24948_5651_1_684) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1454 g T (ec24948_5651_1_1465 g T)

theorem ec24948_5651_1_1596 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_706 ec24948_5651_1_684) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1595 g T ec24948_5651_1_650

theorem ec24948_5651_1_1597 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_893) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_893 Bool.false (nat_lit 15) (ec24948_5651_1_1594 g T)

theorem ec24948_5651_1_1598 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_623 g T) (ec24948_5651_1_605 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_941 ec24948_5651_1_745) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1517 g T (ec24948_5651_1_1379 g T)

theorem ec24948_5651_1_1599 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_891) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_891 Bool.false (nat_lit 127) (ec24948_5651_1_1596 g T)

theorem ec24948_5651_1_1600 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_898 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_897 ec24948_5651_1_898) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_897 ec24948_5651_1_898 Bool.false Bool.false (ec24948_5651_1_1597 g T)

theorem ec24948_5651_1_1602 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_420 g) (ec24948_5651_1_382 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_932 ec24948_5651_1_755) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1546 g T (ec24948_5651_1_1349 g T)

theorem ec24948_5651_1_1603 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_941 ec24948_5651_1_745) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1598 g T (ec24948_5651_1_1208 g T hT)

theorem ec24948_5651_1_1604 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_932 ec24948_5651_1_755) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1602 g T (ec24948_5651_1_1185 g)

theorem ec24948_5651_1_1605 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec24948_5651_1_472 (ec24948_5651_1_73 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_682 ec24948_5651_1_678) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1469 g T (ec24948_5651_1_1472 g T)

theorem ec24948_5651_1_1606 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_993) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_993 Bool.false (nat_lit 15) (ec24948_5651_1_1603 g T hT)

theorem ec24948_5651_1_1607 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_682 ec24948_5651_1_678) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1605 g T (ec24948_5651_1_1168 g)

theorem ec24948_5651_1_1608 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_990) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_990 Bool.false (nat_lit 15) (ec24948_5651_1_1604 g T)

theorem ec24948_5651_1_1609 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_536 ec24948_5651_1_790) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1601 g T (ec24948_5651_1_1208 g T hT)

theorem ec24948_5651_1_1610 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.mul (Nat.succ (nat_lit 63)) ec24948_5651_1_890) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1130 g T ec24948_5651_1_890 Bool.false (nat_lit 63) (ec24948_5651_1_1609 g T hT)

theorem ec24948_5651_1_1611 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_964 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_995 ec24948_5651_1_964) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_995 ec24948_5651_1_964 Bool.false Bool.false (ec24948_5651_1_1606 g T hT)

theorem ec24948_5651_1_1612 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_883) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_883 Bool.false (nat_lit 127) (ec24948_5651_1_1607 g T)

theorem ec24948_5651_1_1613 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_77 ec24948_5651_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_612 ec24948_5651_1_727) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1537 g T (ec24948_5651_1_1412 g T)

theorem ec24948_5651_1_1614 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_612 ec24948_5651_1_727) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1613 g T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec24948_5651_1_1615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_981 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_992 ec24948_5651_1_981) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_992 ec24948_5651_1_981 Bool.false Bool.false (ec24948_5651_1_1608 g T)

theorem ec24948_5651_1_1616 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE ec24948_5651_1_376 ec24948_5651_1_128 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_616 ec24948_5651_1_743) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1542 g T (ec24948_5651_1_1407 g T)

theorem ec24948_5651_1_1617 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_616 ec24948_5651_1_743) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1616 g T ec24948_5651_1_243

theorem ec24948_5651_1_1618 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 1295)) ec24948_5651_1_866) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_866 Bool.false (nat_lit 1295) (ec24948_5651_1_1614 g T)

theorem ec24948_5651_1_1619 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_887 ec24948_5651_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_887 ec24948_5651_1_1000 Bool.false Bool.false (ec24948_5651_1_1612 g T)

theorem ec24948_5651_1_1620 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_353 g) (ec24948_5651_1_143 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_685 ec24948_5651_1_671) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1482 g T (ec24948_5651_1_1478 g T)

theorem ec24948_5651_1_1621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_685 ec24948_5651_1_671) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1620 g T (ec24948_5651_1_257 g)

theorem ec24948_5651_1_1623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 4)) ec24948_5651_1_884) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_884 Bool.false (nat_lit 4) (ec24948_5651_1_1617 g T)

theorem ec24948_5651_1_1624 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 31)) ec24948_5651_1_874) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_874 Bool.false (nat_lit 31) (ec24948_5651_1_1621 g T)

theorem ec24948_5651_1_1625 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_856 ec24948_5651_1_963) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1453 g T (ec24948_5651_1_1519 g T)

theorem ec24948_5651_1_1626 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1032 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_872 ec24948_5651_1_1032) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_872 ec24948_5651_1_1032 Bool.false Bool.false (ec24948_5651_1_1618 g T)

theorem ec24948_5651_1_1627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_885 ec24948_5651_1_936) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_885 ec24948_5651_1_936 Bool.false Bool.false (ec24948_5651_1_1624 g T)

theorem ec24948_5651_1_1629 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_621 g) (ec24948_5651_1_123 T)) (Nat.add ec24948_5651_1_656 ec24948_5651_1_662) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1494 g T (ec24948_5651_1_1486 g T)

theorem ec24948_5651_1_1636 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_90 ec24948_5651_1_218 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_924 ec24948_5651_1_704) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1586 g T (ec24948_5651_1_1442 g T)

theorem ec24948_5651_1_1637 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_924 ec24948_5651_1_704) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1636 g T ec24948_5651_1_238

theorem ec24948_5651_1_1638 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_919 ec24948_5651_1_1023) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1286 g T (ec24948_5651_1_1625 g T)

theorem ec24948_5651_1_1639 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 127)) ec24948_5651_1_987) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_987 Bool.false (nat_lit 127) (ec24948_5651_1_1637 g T)

theorem ec24948_5651_1_1640 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_333 g T) (ec24948_5651_1_281 g T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_930 ec24948_5651_1_639) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1544 g T (ec24948_5651_1_1501 g T)

theorem ec24948_5651_1_1641 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_930 ec24948_5651_1_639) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1640 g T (ec24948_5651_1_1174 g T hT)

theorem ec24948_5651_1_1642 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1018 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_988 ec24948_5651_1_1018) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_988 ec24948_5651_1_1018 Bool.false Bool.false (ec24948_5651_1_1639 g T)

theorem ec24948_5651_1_1643 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec24948_5651_1_1149 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_407 g T) ec24948_5651_1_373) (Nat.add ec24948_5651_1_619 ec24948_5651_1_620) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1530 g T (ec24948_5651_1_1536 g T)

theorem ec24948_5651_1_1644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_979) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_979 Bool.false (nat_lit 15) (ec24948_5651_1_1641 g T hT)

theorem ec24948_5651_1_1645 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real ec24948_5651_1_347 ec24948_5651_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_594 ec24948_5651_1_607) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1541 g T (ec24948_5651_1_1529 g T)

theorem ec24948_5651_1_1646 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_594 ec24948_5651_1_607) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1645 g T ec24948_5651_1_440

theorem ec24948_5651_1_1647 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_248 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_76 g) (ec24948_5651_1_79 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_627 ec24948_5651_1_929) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1526 g T (ec24948_5651_1_1551 g T)

theorem ec24948_5651_1_1648 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_624 ec24948_5651_1_940) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1559 g T (ec24948_5651_1_1507 g T)

theorem ec24948_5651_1_1649 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 4233)) ec24948_5651_1_810) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_810 Bool.false (nat_lit 4233) (ec24948_5651_1_1646 g T)

theorem ec24948_5651_1_1650 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1019 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_813 ec24948_5651_1_1019) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_813 ec24948_5651_1_1019 Bool.false Bool.false (ec24948_5651_1_1649 g T)

theorem ec24948_5651_1_1651 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_621 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_471 g) ec24948_5651_1_77) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_655 ec24948_5651_1_916) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1495 g T (ec24948_5651_1_1582 g T)

theorem ec24948_5651_1_1652 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_655 ec24948_5651_1_916) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1651 g T ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec24948_5651_1_609 g) (ec24948_5651_1_456 g) Bool.false (nat_lit 2) (nat_lit 1) (ec24948_5651_1_600 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec24948_5651_1_1177 g))

theorem ec24948_5651_1_1653 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_407 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_248 g) (ec24948_5651_1_169 g T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_614 ec24948_5651_1_912) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1531 g T (ec24948_5651_1_1574 g T)

theorem ec24948_5651_1_1654 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_975) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_975 Bool.false (nat_lit 15) (ec24948_5651_1_1652 g T)

theorem ec24948_5651_1_1655 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1069 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_978 ec24948_5651_1_1069) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_978 ec24948_5651_1_1069 Bool.false Bool.false (ec24948_5651_1_1654 g T)

theorem ec24948_5651_1_1657 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_947 ec24948_5651_1_948) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1572 g T hT (ec24948_5651_1_1576 g T)

theorem ec24948_5651_1_1658 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_1086 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1027 ec24948_5651_1_1086) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_1027 ec24948_5651_1_1086 Bool.false Bool.false (ec24948_5651_1_1657 g T hT)

theorem ec24948_5651_1_1659 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Real Real.instLE (ec24948_5651_1_623 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_407 g T) ec24948_5651_1_373) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_742 ec24948_5651_1_819) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1394 g T (ec24948_5651_1_1643 g T)

theorem ec24948_5651_1_1660 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Real (ec24948_5651_1_669 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec24948_5651_1_621 g) (ec24948_5651_1_123 T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_643 ec24948_5651_1_859) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1505 g T (ec24948_5651_1_1629 g T)

theorem ec24948_5651_1_1661 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_643 ec24948_5651_1_859) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1660 g T ((ec24948_5651_1_636 g T).2.2.2.2.2.2.2.2.2.2.1 ((ec24948_5651_1_636 g T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec24948_5651_1_106 (ec24948_5651_1_785 g) (Nat.add ec24948_5651_1_263 ec24948_5651_1_318) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_609 g) (nat_lit 0) (ec24948_5651_1_138 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_5651_1_802 g)) (ec24948_5651_1_804 g (nat_lit 1) (ec24948_5651_1_609 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec24948_5651_1_1012 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5651_1_802 g) ec24948_5651_1_263 ec24948_5651_1_318 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5651_1_802 g) ec24948_5651_1_209 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec24948_5651_1_802 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_457 g) (nat_lit 0) ec24948_5651_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5651_1_802 g)) (ec24948_5651_1_803 g ec24948_5651_1_21 (ec24948_5651_1_457 g) (ec24948_5651_1_632 g) (ec24948_5651_1_801 g)) (ec24948_5651_1_1177 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5651_1_802 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec24948_5651_1_457 g)) (ec24948_5651_1_609 g) ec24948_5651_1_222 ec24948_5651_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5651_1_802 g) (ec24948_5651_1_457 g) ec24948_5651_1_190 (nat_lit 2) (ec24948_5651_1_804 g ec24948_5651_1_21 (ec24948_5651_1_457 g) (ec24948_5651_1_632 g) (ec24948_5651_1_801 g))) (ec24948_5651_1_803 g (nat_lit 1) (ec24948_5651_1_609 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec24948_5651_1_1012 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec24948_5651_1_609 g) (ec24948_5651_1_456 g) Bool.false (nat_lit 2) (nat_lit 0) (ec24948_5651_1_600 g))))) (ec24948_5651_1_574 T hT)))

theorem ec24948_5651_1_1662 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_952 ec24948_5651_1_894) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1569 g T hT (ec24948_5651_1_1610 g T hT)

theorem ec24948_5651_1_1663 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.mul (Nat.succ (nat_lit 15)) ec24948_5651_1_960) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1153 g T ec24948_5651_1_960 Bool.false (nat_lit 15) (ec24948_5651_1_1661 g T hT)

theorem ec24948_5651_1_1664 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_885 ec24948_5651_1_936) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1627 g T (ec24948_5651_1_1552 g T)

theorem ec24948_5651_1_1665 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_872 ec24948_5651_1_1032) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1626 g T (ec24948_5651_1_1567 g T)

theorem ec24948_5651_1_1666 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1107 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1087 ec24948_5651_1_1107) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_1087 ec24948_5651_1_1107 Bool.false Bool.false (ec24948_5651_1_1665 g T)

theorem ec24948_5651_1_1667 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_931 ec24948_5651_1_888) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1585 g T (ec24948_5651_1_1623 g T)

theorem ec24948_5651_1_1668 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_887 ec24948_5651_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1619 g T (ec24948_5651_1_1590 g T)

theorem ec24948_5651_1_1669 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_897 ec24948_5651_1_898) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1600 g T (ec24948_5651_1_1599 g T)

theorem ec24948_5651_1_1670 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1083 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1038 ec24948_5651_1_1083) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_1038 ec24948_5651_1_1083 Bool.false Bool.false (ec24948_5651_1_1668 g T)

theorem ec24948_5651_1_1671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1030 ec24948_5651_1_1082) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1539 g T (ec24948_5651_1_1638 g T)

theorem ec24948_5651_1_1673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) ec24948_5651_1_1134 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1133 ec24948_5651_1_1134) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1124 g T ec24948_5651_1_1133 ec24948_5651_1_1134 Bool.false Bool.false (ec24948_5651_1_1671 g T)

theorem ec24948_5651_1_1675 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_992 ec24948_5651_1_981) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1615 g T (ec24948_5651_1_1644 g T hT)

theorem ec24948_5651_1_1677 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_950 ec24948_5651_1_1024) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1579 g T hT (ec24948_5651_1_1662 g T hT)

theorem ec24948_5651_1_1678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1033 ec24948_5651_1_1013) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1571 g T (ec24948_5651_1_1669 g T)

theorem ec24948_5651_1_1679 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_995 ec24948_5651_1_964) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1611 g T hT (ec24948_5651_1_1663 g T hT)

theorem ec24948_5651_1_1680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_813 ec24948_5651_1_1019) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1650 g T (ec24948_5651_1_1664 g T)

theorem ec24948_5651_1_1681 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_988 ec24948_5651_1_1018) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1642 g T (ec24948_5651_1_1667 g T)

theorem ec24948_5651_1_1682 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1091 ec24948_5651_1_1136) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_1091 ec24948_5651_1_1136 Bool.false Bool.false (ec24948_5651_1_1681 g T)

theorem ec24948_5651_1_1683 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1027 ec24948_5651_1_1086) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1658 g T hT (ec24948_5651_1_1677 g T hT)

theorem ec24948_5651_1_1684 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_978 ec24948_5651_1_1069) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1655 g T (ec24948_5651_1_1679 g T hT)

theorem ec24948_5651_1_1685 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1038 ec24948_5651_1_1083) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1670 g T (ec24948_5651_1_1675 g T hT)

theorem ec24948_5651_1_1686 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1101 ec24948_5651_1_1115) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_1101 ec24948_5651_1_1115 Bool.false Bool.false (ec24948_5651_1_1684 g T hT)

theorem ec24948_5651_1_1689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1087 ec24948_5651_1_1107) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec24948_5651_1_1666 g T (ec24948_5651_1_1678 g T)

theorem ec24948_5651_1_1690 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1133 ec24948_5651_1_1134) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1673 g T (ec24948_5651_1_1683 g T hT)

theorem ec24948_5651_1_1691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1091 ec24948_5651_1_1136) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1682 g T (ec24948_5651_1_1685 g T hT)

theorem ec24948_5651_1_1692 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) ec24948_5651_1_1170 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1149 g T) (Nat.add ec24948_5651_1_1167 ec24948_5651_1_1170) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1161 g T ec24948_5651_1_1167 ec24948_5651_1_1170 Bool.false Bool.false (ec24948_5651_1_1691 g T hT)

theorem ec24948_5651_1_1693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1123 g T) (Nat.add ec24948_5651_1_1143 ec24948_5651_1_1176) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1688 g T (ec24948_5651_1_1690 g T hT)

theorem ec24948_5651_1_1694 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_623 g T) (ec24948_5651_1_490 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1511 g T (ec24948_5651_1_1693 g T hT)

theorem ec24948_5651_1_1695 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_5651_1_484 g T) (ec24948_5651_1_613 g T) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_5651_1_484 g T) (ec24948_5651_1_613 g T)) (ec24948_5651_1_490 g T) (ec24948_5651_1_623 g T) (ec24948_5651_1_107 (nat_lit 0) (ec24948_5651_1_484 g T) (ec24948_5651_1_613 g T) (ec24948_5651_1_1186 g T hT)) (ec24948_5651_1_1694 g T hT)

theorem ec24948_5651_1_1696 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LT.lt.{0} Real Real.instLT (ec24948_5651_1_613 g T) (ec24948_5651_1_484 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec24948_5651_1_484 g T) (ec24948_5651_1_613 g T) (ec24948_5651_1_1695 g T hT)

theorem ec24948_5651_1_1697 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add ec24948_5651_1_322 ec24948_5651_1_267) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1046 g T (ec24948_5651_1_613 g T) (ec24948_5651_1_484 g T) ec24948_5651_1_322 ec24948_5651_1_267 (ec24948_5651_1_1044 g T ec24948_5651_1_108 (ec24948_5651_1_613 g T) (ec24948_5651_1_764 g T) (ec24948_5651_1_1190 g T)) (ec24948_5651_1_1042 g T (nat_lit 1) (ec24948_5651_1_484 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec24948_5651_1_1201 g T)) (ec24948_5651_1_1696 g T hT)

theorem ec24948_5651_1_1698 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.mul (Nat.succ (nat_lit 1)) ec24948_5651_1_455) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1047 g T ec24948_5651_1_455 Bool.true (nat_lit 1) (ec24948_5651_1_1697 g T hT)

theorem ec24948_5651_1_1699 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_378 ec24948_5651_1_321) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1071 g T (ec24948_5651_1_613 g T) (ec24948_5651_1_484 g T) ec24948_5651_1_378 ec24948_5651_1_321 (ec24948_5651_1_1065 g T ec24948_5651_1_148 (ec24948_5651_1_613 g T) (ec24948_5651_1_827 g T) (ec24948_5651_1_1191 g T)) (ec24948_5651_1_1062 g T ec24948_5651_1_37 (ec24948_5651_1_484 g T) (ec24948_5651_1_423 g T) (ec24948_5651_1_1204 g T)) (ec24948_5651_1_1696 g T hT)

theorem ec24948_5651_1_1700 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_368 ec24948_5651_1_325) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1077 g T (ec24948_5651_1_613 g T) (ec24948_5651_1_484 g T) ec24948_5651_1_368 ec24948_5651_1_325 (ec24948_5651_1_1063 g T ec24948_5651_1_146 (ec24948_5651_1_613 g T) (ec24948_5651_1_825 g T) (ec24948_5651_1_1192 g T)) (ec24948_5651_1_1064 g T ec24948_5651_1_1 (ec24948_5651_1_484 g T) (ec24948_5651_1_430 g T) (ec24948_5651_1_1205 g T)) (ec24948_5651_1_1696 g T hT)

theorem ec24948_5651_1_1701 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.mul (Nat.succ (nat_lit 7)) ec24948_5651_1_492) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1076 g T ec24948_5651_1_492 Bool.true (nat_lit 7) (ec24948_5651_1_1700 g T hT)

theorem ec24948_5651_1_1702 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.mul (Nat.succ (nat_lit 1)) ec24948_5651_1_493) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1080 g T ec24948_5651_1_493 Bool.true (nat_lit 1) (ec24948_5651_1_1699 g T hT)

theorem ec24948_5651_1_1703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add ec24948_5651_1_354 ec24948_5651_1_473) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1049 g T ec24948_5651_1_354 ec24948_5651_1_473 Bool.true Bool.true (ec24948_5651_1_1046 g T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_613 g T) (nat_lit 0) ec24948_5651_1_336 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5651_1_1045 g T)) (ec24948_5651_1_1195 g T) (ec24948_5651_1_1206 g T hT)) (ec24948_5651_1_1698 g T hT)

theorem ec24948_5651_1_1704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_388 ec24948_5651_1_516) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1217 g T hT (ec24948_5651_1_1702 g T hT)

theorem ec24948_5651_1_1705 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_401 ec24948_5651_1_515) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1218 g T hT (ec24948_5651_1_1701 g T hT)

theorem ec24948_5651_1_1706 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1045 g T) (Nat.add ec24948_5651_1_491 ec24948_5651_1_603) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1049 g T ec24948_5651_1_491 ec24948_5651_1_603 Bool.false Bool.true (ec24948_5651_1_1047 g T ec24948_5651_1_479 Bool.false (nat_lit 1) (ec24948_5651_1_1048 g T (ec24948_5651_1_484 g T) (ec24948_5651_1_548 g T) ec24948_5651_1_277 ec24948_5651_1_375 (ec24948_5651_1_1044 g T (nat_lit 1) (ec24948_5651_1_484 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec24948_5651_1_1201 g T)) (ec24948_5651_1_1042 g T ec24948_5651_1_192 (ec24948_5651_1_548 g T) (ec24948_5651_1_983 g T) (ec24948_5651_1_1146 g T)) (ec24948_5651_1_1017 g T))) (ec24948_5651_1_1703 g T hT)

theorem ec24948_5651_1_1707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1068 g T) (Nat.add ec24948_5651_1_739 ec24948_5651_1_660) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1333 g T (ec24948_5651_1_1704 g T hT)

theorem ec24948_5651_1_1708 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec24948_5651_1_1061 g T) (Nat.add ec24948_5651_1_746 ec24948_5651_1_658) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1336 g T (ec24948_5651_1_1705 g T hT)

theorem ec24948_5651_1_1732 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → Not (@LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_1711 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 48) ec24948_5651_1_268 (ec24948_5651_1_1054 g T) (Nat.add ec24948_5651_1_934 ec24948_5651_1_895) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_1711 g T) (nat_lit 0) (ec24948_5651_1_294 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_5651_1_1068 g T)) (ec24948_5651_1_1723 g T (nat_lit 1) (ec24948_5651_1_1711 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec24948_5651_1_1210 g T)) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true) (ec24948_5651_1_1727 g T ec24948_5651_1_934 ec24948_5651_1_895 Bool.true Bool.true (ec24948_5651_1_1727 g T ec24948_5651_1_570 ec24948_5651_1_824 Bool.true Bool.false (ec24948_5651_1_1071 g T (ec24948_5651_1_1725 g T) (ec24948_5651_1_1709 g T) ec24948_5651_1_387 ec24948_5651_1_429 (ec24948_5651_1_1723 g T ec24948_5651_1_183 (ec24948_5651_1_1725 g T) (ec24948_5651_1_953 g T) (ec24948_5651_1_1182 g T)) (ec24948_5651_1_1062 g T ec24948_5651_1_251 (ec24948_5651_1_1709 g T) (ec24948_5651_1_1021 g T) (ec24948_5651_1_1067 g T)) (ec24948_5651_1_1731 g T h)) (ec24948_5651_1_1317 g T)) (ec24948_5651_1_1707 g T hT))

theorem ec24948_5651_1_1733 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → Not (@LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_215 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec24948_5651_1_215 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_5651_1_215 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_5651_1_1711 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_5651_1_215 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_1710 g T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_5651_1_1711 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_5651_1_1716 g T).1 (ec24948_5651_1_1721 g T)) (ec24948_5651_1_1732 g T hT h))

theorem ec24948_5651_1_1734 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → Not (@LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (h : Not (@LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 47952) ec24948_5651_1_583 (ec24948_5651_1_1147 g T) (Nat.add ec24948_5651_1_1180 ec24948_5651_1_1193) (ec24948_5651_1_1718 g T ec24948_5651_1_1180 ec24948_5651_1_1193 Bool.true Bool.false (ec24948_5651_1_1718 g T ec24948_5651_1_1117 ec24948_5651_1_1145 Bool.true Bool.false (ec24948_5651_1_1718 g T ec24948_5651_1_1035 ec24948_5651_1_1050 Bool.true Bool.false (ec24948_5651_1_1718 g T ec24948_5651_1_928 ec24948_5651_1_984 Bool.false Bool.true (ec24948_5651_1_1717 g T ec24948_5651_1_923 Bool.false (nat_lit 15) (ec24948_5651_1_1566 g T (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hd' g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_5651_1_1712 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24948_5651_1_1722 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec24948_5651_1_104 (ec24948_5651_1_527 g T) (Nat.add ec24948_5651_1_242 ec24948_5651_1_323) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_1722 g T) (nat_lit 0) (ec24948_5651_1_135 ec24948_5651_1_41) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_5651_1_1729 g T)) (ec24948_5651_1_1724 g T ec24948_5651_1_41 (ec24948_5651_1_1722 g T) (ec24948_5651_1_1720 g T) (ec24948_5651_1_1715 g T)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec24948_5651_1_1729 g T) ec24948_5651_1_242 ec24948_5651_1_323 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec24948_5651_1_1729 g T) ec24948_5651_1_189 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec24948_5651_1_1729 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_1710 g T) (nat_lit 0) ec24948_5651_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec24948_5651_1_1729 g T)) (ec24948_5651_1_1714 g T (nat_lit 1) (ec24948_5651_1_1710 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec24948_5651_1_1719 g T)) (ec24948_5651_1_1721 g T))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec24948_5651_1_1729 g T) (ec24948_5651_1_165 g T) (ec24948_5651_1_1722 g T) ec24948_5651_1_178 ec24948_5651_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec24948_5651_1_1729 g T) (ec24948_5651_1_1710 g T) ec24948_5651_1_158 (nat_lit 3) (ec24948_5651_1_1724 g T (nat_lit 1) (ec24948_5651_1_1710 g T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec24948_5651_1_1719 g T))) (ec24948_5651_1_1714 g T ec24948_5651_1_41 (ec24948_5651_1_1722 g T) (ec24948_5651_1_1720 g T) (ec24948_5651_1_1715 g T)) (ec24948_5651_1_665 g T))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec24948_5651_1_1712 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_5651_1_1712 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_5651_1_1730 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_5651_1_1712 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_5651_1_1730 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec24948_5651_1_1712 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H_pos g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 36) ec24948_5651_1_249 (ec24948_5651_1_1037 g T) (Nat.add ec24948_5651_1_886 ec24948_5651_1_780) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_1730 g T) (nat_lit 0) (ec24948_5651_1_261 ec24948_5651_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec24948_5651_1_1045 g T)) (ec24948_5651_1_1726 g T ec24948_5651_1_12 (ec24948_5651_1_1730 g T) (ec24948_5651_1_509 g T) (ec24948_5651_1_1196 g T)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec24948_5651_1_1728 g T ec24948_5651_1_886 ec24948_5651_1_780 Bool.true Bool.true (ec24948_5651_1_1728 g T ec24948_5651_1_523 ec24948_5651_1_792 Bool.true Bool.false (ec24948_5651_1_1046 g T (ec24948_5651_1_1725 g T) (ec24948_5651_1_1709 g T) ec24948_5651_1_355 ec24948_5651_1_395 (ec24948_5651_1_1726 g T ec24948_5651_1_163 (ec24948_5651_1_1725 g T) (ec24948_5651_1_908 g T) (ec24948_5651_1_1179 g T)) (ec24948_5651_1_1042 g T ec24948_5651_1_205 (ec24948_5651_1_1709 g T) (ec24948_5651_1_1003 g T) (ec24948_5651_1_1043 g T)) (ec24948_5651_1_1731 g T h)) (ec24948_5651_1_1301 g T)) (ec24948_5651_1_1706 g T hT)))))))))) (ec24948_5651_1_1648 g T)) (ec24948_5651_1_1680 g T)) (ec24948_5651_1_1689 g T)) (ec24948_5651_1_1692 g T hT (ec24948_5651_1_1686 g T hT (ec24948_5651_1_1718 g T ec24948_5651_1_1057 ec24948_5651_1_1029 Bool.false Bool.false (ec24948_5651_1_1718 g T ec24948_5651_1_973 ec24948_5651_1_980 Bool.false Bool.false (ec24948_5651_1_1717 g T ec24948_5651_1_971 Bool.false (nat_lit 15) (ec24948_5651_1_1653 g T ((ec24948_5651_1_1716 g T).2.2.2.2.1 (ec24948_5651_1_1732 g T hT h)))) (ec24948_5651_1_1717 g T ec24948_5651_1_976 Bool.false (nat_lit 15) (ec24948_5651_1_1647 g T ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)).2.2.2.2.2.2.2.2.2.2.1 (ec24948_5651_1_1733 g T hT h))))) (ec24948_5651_1_1718 g T ec24948_5651_1_925 ec24948_5651_1_969 Bool.false Bool.false (ec24948_5651_1_1717 g T ec24948_5651_1_920 Bool.false (nat_lit 15) (ec24948_5651_1_1560 g T (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec24948_5651_1_1710 g T) (ec24948_5651_1_659 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth_le g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec24948_5651_1_1710 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec24948_5651_1_1710 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec24948_5651_1_1711 g T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec24948_5651_1_360 g T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec24948_5651_1_215 g) (ec24948_5651_1_1733 g T hT h))) (ec24948_5651_1_1732 g T hT h)))))) (ec24948_5651_1_1717 g T ec24948_5651_1_965 Bool.false (nat_lit 15) (ec24948_5651_1_1659 g T (ec24948_5651_1_107 (nat_lit 2) (ec24948_5651_1_613 g T) (ec24948_5651_1_1711 g T) (ec24948_5651_1_1206 g T hT) (ec24948_5651_1_1227 g T (ec24948_5651_1_1713 g T ec24948_5651_1_944 ec24948_5651_1_905 Bool.true Bool.true (ec24948_5651_1_1713 g T ec24948_5651_1_589 ec24948_5651_1_831 Bool.true Bool.false (ec24948_5651_1_1076 g T ec24948_5651_1_571 Bool.true (nat_lit 3) (ec24948_5651_1_1077 g T (ec24948_5651_1_1725 g T) (ec24948_5651_1_1709 g T) ec24948_5651_1_385 ec24948_5651_1_432 (ec24948_5651_1_1063 g T ec24948_5651_1_196 (ec24948_5651_1_1725 g T) (ec24948_5651_1_951 g T) (ec24948_5651_1_1181 g T)) (ec24948_5651_1_1064 g T ec24948_5651_1_247 (ec24948_5651_1_1709 g T) (ec24948_5651_1_1022 g T) (ec24948_5651_1_1059 g T)) (ec24948_5651_1_1731 g T h))) (ec24948_5651_1_1329 g T)) (ec24948_5651_1_1708 g T hT))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec24948_5651_1_1735 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec24948_5651_1_809 g T) (ec24948_5651_1_681 g T)) (ec24948_5651_1_1734 g T hT)

theorem ec24948_5651_1_1736 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Eq.{1} Real (ec24948_5651_1_578 g T) (ec24948_5651_1_366 g T) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_5651_1_687 g T) (ec24948_5651_1_578 g T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_5651_1_526 g T) (ec24948_5651_1_366 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Mathlib.Tactic.LinearCombination.add_le_eq.{0} Real (ec24948_5651_1_687 g T) (ec24948_5651_1_578 g T) (ec24948_5651_1_526 g T) (ec24948_5651_1_366 g T) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedAddMonoid (ec24948_5651_1_1735 g T hT)

theorem ec24948_5651_1_1737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_5651_1_687 g T) (ec24948_5651_1_578 g T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_5651_1_526 g T) (ec24948_5651_1_366 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1736 g T hT (@Mathlib.Tactic.LinearCombination.mul_const_eq.{0} Real (ec24948_5651_1_464 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.d g) Real.instMul (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low_plus g) (ec24948_5651_1_254 g T))

theorem ec24948_5651_1_1738 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_5651_1_647 g T) (ec24948_5651_1_711 g T)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid)))) (ec24948_5651_1_763 g T) (ec24948_5651_1_865 g T)) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec24948_5651_1_647 g T) (ec24948_5651_1_763 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Mathlib.Tactic.LinearCombination.le_of_le.{0} Real (ec24948_5651_1_865 g T) (ec24948_5651_1_647 g T) (ec24948_5651_1_711 g T) (ec24948_5651_1_763 g T) Real.instAddCommMonoid Real.partialOrder Real.instIsOrderedCancelAddMonoid (ec24948_5651_1_1737 g T hT)

theorem ec24948_5651_1_1739 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec24948_5651_1_647 g T) (ec24948_5651_1_763 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ ec24948_5651_1_1738 g T hT (ec24948_5651_1_1635 g T)

theorem ec24948_5651_1_1740 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_145 (ec24948_5651_1_145 (ec24948_5651_1_149 (ec24948_5651_1_253 (ec24948_5651_1_206 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec24948_5651_1_89 T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_145 (ec24948_5651_1_145 (ec24948_5651_1_149 (ec24948_5651_1_253 (ec24948_5651_1_206 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec24948_5651_1_89 T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_647 g T) (ec24948_5651_1_763 g T)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_145 (ec24948_5651_1_145 (ec24948_5651_1_149 (ec24948_5651_1_253 (ec24948_5651_1_206 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec24948_5651_1_89 T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_647 g T) (ec24948_5651_1_763 g T))) (@ec24948_5651_1_8 (ec24948_5651_1_75 (@instHAdd.{0} Real (@AddZero.toAdd.{0} Real ec24948_5651_1_117)) (ec24948_5651_1_5 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real ec24948_5651_1_117))) (ec24948_5651_1_206 g)) (ec24948_5651_1_206 g) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_145 (ec24948_5651_1_145 (ec24948_5651_1_149 _a (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec24948_5651_1_89 T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T)) (@zero_add.{0} Real ec24948_5651_1_3 (ec24948_5651_1_206 g)))) (ec24948_5651_1_1739 g T hT)

theorem ec24948_5651_1_1741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_145 (ec24948_5651_1_145 (ec24948_5651_1_149 (ec24948_5651_1_253 (ec24948_5651_1_206 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec24948_5651_1_89 T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_145 (ec24948_5651_1_145 (ec24948_5651_1_149 (ec24948_5651_1_253 (ec24948_5651_1_206 g)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec24948_5651_1_89 T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T))) (@ec24948_5651_1_8 (ec24948_5651_1_48 g) (ec24948_5651_1_206 g) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_145 (ec24948_5651_1_145 (ec24948_5651_1_149 (ec24948_5651_1_253 _a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)) (ec24948_5651_1_89 T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.H g)) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate.eq_1 g))) (ec24948_5651_1_1740 g T hT)

theorem ec24948_5651_1_1742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_398 T (ec24948_5651_1_504 g T)) (ec24948_5651_1_215 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_398 T (ec24948_5651_1_504 g T)) (ec24948_5651_1_215 g))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_398 T (ec24948_5651_1_504 g T)) (ec24948_5651_1_215 g))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_763 g T))) (@ec24948_5651_1_8 ec24948_5651_1_292 ec24948_5651_1_410 (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_398 T (ec24948_5651_1_270 _a (ec24948_5651_1_260 g T))) (ec24948_5651_1_215 g))) (@Nat.cast_ofNat.{0} Real (nat_lit 3) ec24948_5651_1_182 ec24948_5651_1_239))) (ec24948_5651_1_1741 g T hT)

theorem ec24948_5651_1_1743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_532 g T) (ec24948_5651_1_215 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_532 g T) (ec24948_5651_1_215 g))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_398 T (ec24948_5651_1_504 g T)) (ec24948_5651_1_215 g))) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_532 g T) (ec24948_5651_1_215 g))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_398 T (ec24948_5651_1_504 g T)) (ec24948_5651_1_215 g)))) (@ec24948_5651_1_8 (ec24948_5651_1_211 (ec24948_5651_1_283 g T)) (ec24948_5651_1_504 g T) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_398 T _a) (ec24948_5651_1_215 g))) (@Nat.cast_mul.{0} Real ec24948_5651_1_65 ec24948_5651_1_110 (ec24948_5651_1_58 g T)))) (ec24948_5651_1_1742 g T hT)

theorem ec24948_5651_1_1744 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_447 g T (ec24948_5651_1_215 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_447 g T (ec24948_5651_1_215 g))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_532 g T) (ec24948_5651_1_215 g))) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_447 g T (ec24948_5651_1_215 g))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 (ec24948_5651_1_532 g T) (ec24948_5651_1_215 g)))) (@ec24948_5651_1_8 (ec24948_5651_1_195 (ec24948_5651_1_372 g T)) (ec24948_5651_1_532 g T) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_145 _a (ec24948_5651_1_215 g))) (@Nat.cast_sub.{0} Real ec24948_5651_1_70 (ec24948_5651_1_283 g T) T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.three_depth_le g T)))) (ec24948_5651_1_1743 g T hT)

theorem ec24948_5651_1_1745 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_829 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_829 g T)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_447 g T (ec24948_5651_1_215 g))) ((by (try delta DistribLattice.toLattice instDistribLatticeOfLinearOrder Real.linearOrder AddGroupWithOne.toAddGroup Ring.toAddGroupWithOne Real.instRing AddGroupWithOne.toIntCast); exact (@ec24948_5651_1_8 (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_712 g)))) (ec24948_5651_1_215 g) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_447 g T _a)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.value g)))) (ec24948_5651_1_1744 g T hT)

theorem ec24948_5651_1_1746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_844 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_844 g T))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (ec24948_5651_1_829 g T)) ((by (try delta Semiring.toMonoid Ring.toSemiring); exact (@ec24948_5651_1_8 (Real.log (ec24948_5651_1_237 (ec24948_5651_1_774 g) (ec24948_5651_1_372 g T))) (ec24948_5651_1_829 g T) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) _a) (Real.log_pow (ec24948_5651_1_774 g) (ec24948_5651_1_372 g T))))) (ec24948_5651_1_1745 g T hT)

theorem ec24948_5651_1_1747 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_822 g T))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_822 g T)))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_844 g T))) ((by (try delta Real.lattice Real.instAddGroup); exact (@ec24948_5651_1_8 (ec24948_5651_1_236 (ec24948_5651_1_822 g T)) (ec24948_5651_1_844 g T) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log _a)) (@abs_pow.{0} Real Real.instRing Real.linearOrder Real.instIsOrderedRing (ec24948_5651_1_730 g) (ec24948_5651_1_372 g T))))) (ec24948_5651_1_1746 g T hT)

theorem ec24948_5651_1_1748 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_808 g T)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_808 g T))))) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_822 g T)))) ((by (try delta Real.instIntCast); exact (@ec24948_5651_1_8 (ec24948_5651_1_155 (ec24948_5651_1_808 g T)) (ec24948_5651_1_822 g T) (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 _a))) (@Int.cast_pow.{0} Real Real.instRing (ec24948_5651_1_712 g) (ec24948_5651_1_372 g T))))) (ec24948_5651_1_1747 g T hT)

theorem ec24948_5651_1_1749 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @Dvd.dvd.{0} Int Int.instDvd (ec24948_5651_1_808 g T) (ec24948_5651_1_94 g T Bool.true b c)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_808 g T))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @And.intro (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @Dvd.dvd.{0} Int Int.instDvd (ec24948_5651_1_808 g T) (ec24948_5651_1_94 g T Bool.true b c)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_808 g T))))) (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.Point.dvd_S (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool instDecidableEqBool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) T (ec24948_5651_1_58 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.z₀ g) Bool.true) (ec24948_5651_1_1748 g T hT)

theorem ec24948_5651_1_1750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @LE.le.{0} Real Real.instLE (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_94 g T Bool.false b c))) (Real.exp (ec24948_5651_1_505 g T))) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @Dvd.dvd.{0} Int Int.instDvd (ec24948_5651_1_808 g T) (ec24948_5651_1_94 g T Bool.true b c)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_808 g T)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @And.intro (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @LE.le.{0} Real Real.instLE (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_94 g T Bool.false b c))) (Real.exp (ec24948_5651_1_505 g T))) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @Dvd.dvd.{0} Int Int.instDvd (ec24948_5651_1_808 g T) (ec24948_5651_1_94 g T Bool.true b c)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_808 g T)))))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.target_bound g T hT Bool.false ec24948_5651_1_125 (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_20 (ec24948_5651_1_101 g (ec24948_5651_1_152 g))) (ec24948_5651_1_269 g)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_20 (ec24948_5651_1_467 g)) (ec24948_5651_1_269 g)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec24948_5651_1_20 (ec24948_5651_1_101 g (ec24948_5651_1_152 g))) (ec24948_5651_1_269 g)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_20 (ec24948_5651_1_467 g)) (ec24948_5651_1_269 g))) (@congrArg.{1, 1} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) Prop (ec24948_5651_1_152 g) (ec24948_5651_1_439 g) (fun (_a : @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_20 (ec24948_5651_1_101 g _a)) (ec24948_5651_1_269 g)) (@rfl.{1} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) (ec24948_5651_1_152 g)))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE (ec24948_5651_1_20 (ec24948_5651_1_467 g)) (ec24948_5651_1_269 g)) (@LE.le.{0} Real Real.instLE ec24948_5651_1_164 (ec24948_5651_1_269 g)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE (ec24948_5651_1_20 (ec24948_5651_1_467 g)) (ec24948_5651_1_269 g)) (@LE.le.{0} Real Real.instLE ec24948_5651_1_164 (ec24948_5651_1_269 g))) (@congrArg.{1, 1} Nat Prop (ec24948_5651_1_467 g) ec24948_5651_1_96 (fun (_a : Nat) ↦ @LE.le.{0} Real Real.instLE (ec24948_5651_1_20 _a) (ec24948_5651_1_269 g)) (@MvPolynomial.totalDegree_one.{0, 0} Int (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int.instCommSemiring))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE ec24948_5651_1_164 (ec24948_5651_1_269 g)) (@LE.le.{0} Real Real.instLE ec24948_5651_1_314 (ec24948_5651_1_269 g)) ((by (try delta Real.instNatCast); exact (@ec24948_5651_1_8 (ec24948_5651_1_195 ec24948_5651_1_96) ec24948_5651_1_314 (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE _a (ec24948_5651_1_269 g)) ec24948_5651_1_154))) (@Eq.mpr.{0} (@LE.le.{0} Real Real.instLE ec24948_5651_1_314 (ec24948_5651_1_269 g)) (@LE.le.{0} Real Real.instLE ec24948_5651_1_314 ec24948_5651_1_202) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real Real.instLE ec24948_5651_1_314 (ec24948_5651_1_269 g)) (@LE.le.{0} Real Real.instLE ec24948_5651_1_314 ec24948_5651_1_202)) (@ec24948_5651_1_8 (ec24948_5651_1_74 (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real ec24948_5651_1_27)) ec24948_5651_1_202 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) ec24948_5651_1_202 (fun (_a : Real) ↦ @LE.le.{0} Real Real.instLE ec24948_5651_1_314 _a) (@MulZeroClass.zero_mul.{0} Real ec24948_5651_1_27 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)))) (@le_refl.{0} Real Real.instPreorder ec24948_5651_1_314))))) (@LT.lt.le.{0} Real Real.instPreorder ec24948_5651_1_125 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C_pos g))) (ec24948_5651_1_1749 g T hT)

theorem ec24948_5651_1_1751 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → And (@Ne.{1} Int (ec24948_5651_1_808 g T) ec24948_5651_1_100) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @LE.le.{0} Real Real.instLE (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_94 g T Bool.false b c))) (Real.exp (ec24948_5651_1_505 g T))) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @Dvd.dvd.{0} Int Int.instDvd (ec24948_5651_1_808 g T) (ec24948_5651_1_94 g T Bool.true b c)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_808 g T))))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @And.intro (@Ne.{1} Int (ec24948_5651_1_808 g T) ec24948_5651_1_100) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @LE.le.{0} Real Real.instLE (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_94 g T Bool.false b c))) (Real.exp (ec24948_5651_1_505 g T))) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @Dvd.dvd.{0} Int Int.instDvd (ec24948_5651_1_808 g T) (ec24948_5651_1_94 g T Bool.true b c)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_505 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_808 g T))))))) (@pow_ne_zero.{0} Int ec24948_5651_1_32 (ec24948_5651_1_712 g) (@isReduced_of_noZeroDivisors.{0} Int ec24948_5651_1_32 (@NormMulClass.toNoZeroDivisors.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing) Int.instNormMulClass)) (ec24948_5651_1_372 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.nonvanishing g)) (ec24948_5651_1_1750 g T hT)

theorem ec24948_5651_1_1754 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → @Exists.{1} Int fun (d : Int) ↦ And (@Ne.{1} Int d ec24948_5651_1_100) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @LE.le.{0} Real Real.instLE (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_1752 g T Bool.false b c))) (Real.exp (ec24948_5651_1_1753 g T))) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @Dvd.dvd.{0} Int Int.instDvd d (ec24948_5651_1_1752 g T Bool.true b c)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_1753 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 d)))))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) ↦ @Exists.intro.{1} Int (fun (d : Int) ↦ And (@Ne.{1} Int d ec24948_5651_1_100) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @LE.le.{0} Real Real.instLE (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_1752 g T Bool.false b c))) (Real.exp (ec24948_5651_1_1753 g T))) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @Dvd.dvd.{0} Int Int.instDvd d (ec24948_5651_1_1752 g T Bool.true b c)) (@LE.le.{0} Real Real.instLE (ec24948_5651_1_149 (ec24948_5651_1_1753 g T) (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 d))))))) (ec24948_5651_1_808 g T) (ec24948_5651_1_1751 g T hT)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Gain via first probe at infinity and second probe at finite places. -/
lemma gain (hT : 0 < T) :
    ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧
      (∀ b c, |(g.full T g.z₀ false b c : ℝ)| ≤ exp e) ∧
      (∀ b c, d ∣ g.full T g.z₀ true b c) ∧
      e + g.scale.zeta * T * g.height ≤ log |(d : ℝ)| := by
  exact (@Exists.intro Real (fun (e : Real) ↦ @Exists Int fun (d : Int) ↦ And (@Ne Int d ec24948_5651_1_100) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @LE.le Real Real.instLE (ec24948_5651_1_78 (ec24948_5651_1_72 (ec24948_5651_1_1756 g T Bool.false b c))) (Real.exp e)) (And (∀ (b : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row g T) (c : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Deep g T), @Dvd.dvd Int Int.instDvd d (ec24948_5651_1_1756 g T Bool.true b c)) (@LE.le Real Real.instLE (ec24948_5651_1_149 e (ec24948_5651_1_367 g T)) (Real.log (ec24948_5651_1_78 (ec24948_5651_1_72 d))))))) (ec24948_5651_1_505 g T) (ec24948_5651_1_1754 g T hT))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeCongruences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating the target probes

At each helper we transform both probe matrices by the same change of columns.
Modulo the prescribed prime power, this translates and truncates the Taylor
expansions to agree with those at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable {g : JetAgreement} (v : g.Labels) (T : ℕ)

theorem ec98438_982_1_131 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127 ec98438_982_1_18 ec98438_982_1_127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127

theorem ec98438_982_1_165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127 ec98438_982_1_6 ec98438_982_1_50 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec98438_982_1_18 ec98438_982_1_127 ec98438_982_1_6 ec98438_982_1_101 ec98438_982_1_50 ec98438_982_1_131

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
end


