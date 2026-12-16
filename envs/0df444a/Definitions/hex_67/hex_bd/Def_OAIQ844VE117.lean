-- Prove2me | Definitions.hex_67.hex_bd.Def_OAIQ844VE117
-- name    : OAIQ844VE117
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:29:42.807368+00:00
-- url     : https://prove2.me/theorems/67bd7aff-b4e4-56c7-a809-4269aee21ec2
-- title:
--   Definitions bundle OAIQ844VE117 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 731 declarations of OpenAI's Lean: 598 definitions, 132 theorems and 1 other declaration. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.adjust`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_0`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1000`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1002`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1007`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1009`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1010`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1012`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1013`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1014`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1016`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1021`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1022`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1024`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1025`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1026`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1027`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_103`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1031`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1033`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1034`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1035`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1036`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1037`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1038`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1039`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1040`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1041`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1042`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1043`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1044`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1046`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1047`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1049` and 558 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_ManySortedModel_NumberFieldLaws`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/NumberFieldLaws.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE076`, `OAIQ844VE086`, `OAIQ844VE090` and `OAIQ844VE091` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE131`, `OAIQ844VE133`, `OAIQ844VE134`, `OAIQ844VE137` and `OAIQ844VE140`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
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
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_31.hex_7e.Def_OAIQ844VE076
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_87.hex_e1.Def_OAIQ844VE090
import Definitions.hex_07.hex_40.Def_OAIQ844VE091

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

/-! ## Bounds -/

variable (g : Scale B K H)
include g

lemma len_le (i) : a.len i ≤ K * a.size (some i) + 1 := by
  rw [len, Nat.cast_add_one]
  exact add_le_add (Nat.floor_le (mul_nonneg g.Kpos.le (a.size_nonneg g _))) le_rfl

lemma len_le' (i) : a.len i ≤ K * B + 1 :=
  (a.len_le g i).trans (a.step g _)

lemma degree_code (i) : (a.code i).totalDegree ≤ K * a.size i + 1 := by
  cases i with
  | none =>
    rw [code, Option.elim_none, totalDegree_X, Nat.cast_one]
    exact le_add_of_nonneg_left (mul_nonneg g.Kpos.le (a.size_nonneg g _))
  | some i => exact (Nat.cast_le.mpr (Digits.degree ..)).trans (a.len_le g i)

omit g in
theorem ec48127_4474_1_665 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_473 B K) (Nat.add ec48127_4474_1_302 ec48127_4474_1_356) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ ec48127_4474_1_662 B K H g (ec48127_4474_1_474 B K ec48127_4474_1_339 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4474_1_473 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_4474_1_289 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4474_1_278 B K) ec48127_4474_1_87) ec48127_4474_1_221 ec48127_4474_1_261 (ec48127_4474_1_477 B K (ec48127_4474_1_289 B K) ec48127_4474_1_194 (nat_lit 65536) (ec48127_4474_1_470 B K ec48127_4474_1_33 (ec48127_4474_1_289 B K) (ec48127_4474_1_354 B K) (ec48127_4474_1_468 B K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4474_1_473 B K) (ec48127_4474_1_278 B K) ec48127_4474_1_87 ec48127_4474_1_168 ec48127_4474_1_159 (ec48127_4474_1_469 B K ec48127_4474_1_15 (ec48127_4474_1_278 B K) ec48127_4474_1_148 (ec48127_4474_1_539 B K)) (ec48127_4474_1_500 B K (nat_lit 1048576) (ec48127_4474_1_579 B K))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec48127_4474_1_278 B K)).2.1 (ec48127_4474_1_589 B K H g))))

omit g in
theorem ec48127_4474_1_666 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT ec48127_4474_1_100 (ec48127_4474_1_278 B K) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1687945472) ec48127_4474_1_76 (ec48127_4474_1_460 B K) (Nat.add ec48127_4474_1_302 ec48127_4474_1_356) ec48127_4474_1_100 (ec48127_4474_1_278 B K) (Nat.mul (nat_lit 5479424) ec48127_4474_1_132) (ec48127_4474_1_101 ec48127_4474_1_15) (ec48127_4474_1_500 B K (nat_lit 5479424) (ec48127_4474_1_579 B K)) (ec48127_4474_1_470 B K ec48127_4474_1_15 (ec48127_4474_1_278 B K) ec48127_4474_1_148 (ec48127_4474_1_539 B K)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec48127_4474_1_665 B K H g)

omit g in
theorem ec48127_4474_1_667 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (ec48127_4474_1_278 B K) (ec48127_4474_1_279 B K H a) → @LT.lt.{0} Real Real.instLT ec48127_4474_1_100 (ec48127_4474_1_279 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec48127_4474_1_100 (ec48127_4474_1_278 B K) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_666 B K H g)

omit g in
theorem ec48127_4474_1_700 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_4474_1_324 B K H a) (Nat.add ec48127_4474_1_135 ec48127_4474_1_113) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K))) ↦ ec48127_4474_1_334 B K H a ec48127_4474_1_95 (ec48127_4474_1_678 B K H a) ec48127_4474_1_135 ec48127_4474_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4474_1_689 B K H a) ec48127_4474_1_59 ec48127_4474_1_65 (nat_lit 5479423) (ec48127_4474_1_325 B K H a (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21917696)) (ec48127_4474_1_497 B K H a))) (ec48127_4474_1_328 B K H a ec48127_4474_1_19 (ec48127_4474_1_678 B K H a) ec48127_4474_1_183 (ec48127_4474_1_329 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 21917704) ec48127_4474_1_70 (ec48127_4474_1_424 B K H a) (Nat.add ec48127_4474_1_268 ec48127_4474_1_320) ec48127_4474_1_95 (ec48127_4474_1_678 B K H a) (Nat.mul (nat_lit 5479423) ec48127_4474_1_140) (ec48127_4474_1_90 ec48127_4474_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_4474_1_677 B K H a) ec48127_4474_1_59 ec48127_4474_1_140 (nat_lit 5479423) (ec48127_4474_1_680 B K H a)) (ec48127_4474_1_697 B K H a ec48127_4474_1_47 (ec48127_4474_1_678 B K H a) (ec48127_4474_1_675 B K H a) (ec48127_4474_1_672 B K H a)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4474_1_677 B K H a) ec48127_4474_1_268 ec48127_4474_1_320 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_4474_1_677 B K H a) ec48127_4474_1_100 (ec48127_4474_1_686 B K H a) ec48127_4474_1_154 ec48127_4474_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4474_1_677 B K H a) ec48127_4474_1_59 ec48127_4474_1_129 (nat_lit 5479424) (ec48127_4474_1_697 B K H a (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21917704)) (ec48127_4474_1_549 B K H a))) (ec48127_4474_1_691 B K H a ec48127_4474_1_1 (ec48127_4474_1_686 B K H a) ec48127_4474_1_161 (ec48127_4474_1_682 B K H a)) (ec48127_4474_1_667 B K H a g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec48127_4474_1_671 B K) (ec48127_4474_1_686 B K H a) (ec48127_4474_1_699 B K H a h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_4474_1_677 B K H a) (ec48127_4474_1_686 B K H a) (ec48127_4474_1_694 B K H a) ec48127_4474_1_167 ec48127_4474_1_263 (ec48127_4474_1_697 B K H a ec48127_4474_1_1 (ec48127_4474_1_686 B K H a) ec48127_4474_1_161 (ec48127_4474_1_682 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4474_1_677 B K H a) (ec48127_4474_1_678 B K H a) ec48127_4474_1_59 ec48127_4474_1_210 ec48127_4474_1_140 (ec48127_4474_1_691 B K H a ec48127_4474_1_47 (ec48127_4474_1_678 B K H a) (ec48127_4474_1_675 B K H a) (ec48127_4474_1_672 B K H a)) (ec48127_4474_1_680 B K H a)) (ec48127_4474_1_679 B K H a))))

omit g in
theorem ec48127_4474_1_701 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4474_1_678 B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_676 B K H a) (ec48127_4474_1_249 ec48127_4474_1_187) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4474_1_678 B K H a) (nat_lit 0) ec48127_4474_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_4474_1_689 B K H a)) (ec48127_4474_1_695 B K H a) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec48127_4474_1_683 B K H a ec48127_4474_1_187 Bool.true Bool.true (ec48127_4474_1_700 B K H a g h) (ec48127_4474_1_688 B K H a (nat_lit 5479422) (ec48127_4474_1_690 B K H a)))

omit g in
theorem ec48127_4474_1_702 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K)) → False :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 47824) ec48127_4474_1_293 (ec48127_4474_1_562 B K H a) (Nat.add ec48127_4474_1_582 ec48127_4474_1_583) (ec48127_4474_1_681 B K H a ec48127_4474_1_582 ec48127_4474_1_583 Bool.true Bool.true (ec48127_4474_1_681 B K H a ec48127_4474_1_527 ec48127_4474_1_578 Bool.true Bool.false (ec48127_4474_1_681 B K H a ec48127_4474_1_481 ec48127_4474_1_502 Bool.false Bool.true (ec48127_4474_1_696 B K H a ec48127_4474_1_476 Bool.false (nat_lit 63) (ec48127_4474_1_626 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec48127_4474_1_693 B K H a) B (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.hT' B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48127_4474_1_693 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_4474_1_693 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec48127_4474_1_678 B K H a) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec48127_4474_1_674 B K H a).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K (ec48127_4474_1_226 B K H g))) (ec48127_4474_1_701 B K H a g h)))))) (ec48127_4474_1_664 B K H a)) (ec48127_4474_1_670 B K H a)) (ec48127_4474_1_669 B K H a g (ec48127_4474_1_681 B K H a ec48127_4474_1_531 ec48127_4474_1_542 Bool.true Bool.false (ec48127_4474_1_681 B K H a ec48127_4474_1_479 ec48127_4474_1_508 Bool.true Bool.false (ec48127_4474_1_696 B K H a ec48127_4474_1_467 Bool.true (nat_lit 63) (ec48127_4474_1_627 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec48127_4474_1_671 B K) (ec48127_4474_1_686 B K H a) (ec48127_4474_1_699 B K H a h) (ec48127_4474_1_587 B K H g)))) (ec48127_4474_1_658 B K H a g)) (ec48127_4474_1_681 B K H a ec48127_4474_1_513 ec48127_4474_1_514 Bool.false Bool.false (ec48127_4474_1_696 B K H a ec48127_4474_1_510 Bool.false (nat_lit 63) (ec48127_4474_1_650 B K H a ((ec48127_4474_1_674 B K H a).2.2.2.2.2.1 (ec48127_4474_1_701 B K H a g h)))) (ec48127_4474_1_696 B K H a ec48127_4474_1_511 Bool.false (nat_lit 63) (ec48127_4474_1_651 B K H a (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec48127_4474_1_686 B K H a) (ec48127_4474_1_678 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_4474_1_671 B K) (ec48127_4474_1_686 B K H a) (ec48127_4474_1_589 B K H g) (ec48127_4474_1_699 B K H a h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec48127_4474_1_82 (ec48127_4474_1_422 B K H a) (Nat.add ec48127_4474_1_321 ec48127_4474_1_265) (ec48127_4474_1_686 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_4474_1_678 B K H a)) (ec48127_4474_1_98 ec48127_4474_1_9) (Nat.mul (nat_lit 2) ec48127_4474_1_200) (ec48127_4474_1_685 B K H a ec48127_4474_1_9 (ec48127_4474_1_686 B K H a) ec48127_4474_1_165 (ec48127_4474_1_673 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_4474_1_692 B K H a) (ec48127_4474_1_678 B K H a) ec48127_4474_1_200 (nat_lit 2) (ec48127_4474_1_698 B K H a ec48127_4474_1_44 (ec48127_4474_1_678 B K H a) (ec48127_4474_1_355 B K H a) (ec48127_4474_1_434 B K H a))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_4474_1_692 B K H a) ec48127_4474_1_321 ec48127_4474_1_265 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_4474_1_692 B K H a) (ec48127_4474_1_686 B K H a) (ec48127_4474_1_694 B K H a) ec48127_4474_1_166 ec48127_4474_1_269 (ec48127_4474_1_698 B K H a ec48127_4474_1_9 (ec48127_4474_1_686 B K H a) ec48127_4474_1_165 (ec48127_4474_1_673 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_4474_1_692 B K H a) (ec48127_4474_1_678 B K H a) ec48127_4474_1_59 ec48127_4474_1_195 ec48127_4474_1_131 (ec48127_4474_1_684 B K H a) (ec48127_4474_1_685 B K H a (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_4474_1_687 B K H a))) (ec48127_4474_1_679 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_4474_1_692 B K H a) ec48127_4474_1_59 (ec48127_4474_1_678 B K H a) ec48127_4474_1_114 ec48127_4474_1_195 (ec48127_4474_1_698 B K H a (nat_lit 1) ec48127_4474_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec48127_4474_1_687 B K H a)) (ec48127_4474_1_684 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 21917696) ec48127_4474_1_53 (ec48127_4474_1_676 B K H a) (ec48127_4474_1_249 ec48127_4474_1_190) ec48127_4474_1_59 (ec48127_4474_1_678 B K H a) ec48127_4474_1_77 ec48127_4474_1_120 (ec48127_4474_1_515 B K H a) (ec48127_4474_1_695 B K H a) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec48127_4474_1_683 B K H a ec48127_4474_1_190 Bool.true Bool.true (ec48127_4474_1_700 B K H a g h) (ec48127_4474_1_688 B K H a (nat_lit 5479421) (ec48127_4474_1_690 B K H a)))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec48127_4474_1_703 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K)) (ec48127_4474_1_702 B K H a g)

omit g in
theorem ec48127_4474_1_704 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_79 (ec48127_4474_1_338 B K H a) ec48127_4474_1_59) (ec48127_4474_1_278 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @ec48127_4474_1_3 (ec48127_4474_1_79 (ec48127_4474_1_338 B K H a) ec48127_4474_1_59) (ec48127_4474_1_279 B K H a) (ec48127_4474_1_278 B K) (@add_le_add.{0} Real Real.instAdd Real.instPreorder ec48127_4474_1_38 ec48127_4474_1_40 (ec48127_4474_1_338 B K H a) (ec48127_4474_1_207 B K H a) ec48127_4474_1_59 ec48127_4474_1_59 (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.size_L B K H a g) (@ec48127_4474_1_12 ec48127_4474_1_59)) (ec48127_4474_1_703 B K H a g)

omit g in
theorem ec48127_4474_1_705 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_412 B K H a) (ec48127_4474_1_278 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_412 B K H a) (ec48127_4474_1_278 B K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_423 B K H a) (ec48127_4474_1_278 B K)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_412 B K H a) (ec48127_4474_1_278 B K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_423 B K H a) (ec48127_4474_1_278 B K))) (@ec48127_4474_1_11 (ec48127_4474_1_425 B K H a) (ec48127_4474_1_423 B K H a) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) _a (ec48127_4474_1_278 B K)) (@Eq.symm.{1} Real (ec48127_4474_1_423 B K H a) (ec48127_4474_1_425 B K H a) (@add_assoc.{0} Real Real.instAddSemigroup (ec48127_4474_1_216 B K H a) (ec48127_4474_1_273 B K H a) ec48127_4474_1_59)))) (ec48127_4474_1_704 B K H a g)

omit g in
theorem ec48127_4474_1_706 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_4474_1_257 B K H a (ec48127_4474_1_280 B K H a)) (ec48127_4474_1_278 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @ec48127_4474_1_3 (ec48127_4474_1_257 B K H a (ec48127_4474_1_280 B K H a)) (ec48127_4474_1_412 B K H a) (ec48127_4474_1_278 B K) (@add_le_add.{0} Real Real.instAdd Real.instPreorder ec48127_4474_1_38 ec48127_4474_1_40 (ec48127_4474_1_216 B K H a) (ec48127_4474_1_216 B K H a) (ec48127_4474_1_280 B K H a) (ec48127_4474_1_332 B K H a) (@ec48127_4474_1_12 (ec48127_4474_1_216 B K H a)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.degree_code B K H a g (ec48127_4474_1_156 B K H a))) (ec48127_4474_1_705 B K H a g)

omit g in
theorem ec48127_4474_1_707 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_363 B K H a) (ec48127_4474_1_278 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_363 B K H a) (ec48127_4474_1_278 B K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_426 B K H a) (ec48127_4474_1_278 B K)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_363 B K H a) (ec48127_4474_1_278 B K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_426 B K H a) (ec48127_4474_1_278 B K))) (@ec48127_4474_1_11 (ec48127_4474_1_363 B K H a) (ec48127_4474_1_426 B K H a) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) _a (ec48127_4474_1_278 B K)) (@Nat.cast_add.{0} Real ec48127_4474_1_42 (ec48127_4474_1_34 B K H a) (ec48127_4474_1_272 B K H a)))) (ec48127_4474_1_706 B K H a g)

omit g in
theorem ec48127_4474_1_708 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_545 B K H a) (ec48127_4474_1_278 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_545 B K H a) (ec48127_4474_1_278 B K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_363 B K H a) (ec48127_4474_1_278 B K)) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_545 B K H a) (ec48127_4474_1_278 B K)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_363 B K H a) (ec48127_4474_1_278 B K))) (@congrArg.{1, 1} Nat Prop (ec48127_4474_1_103 B K H a (@HPow.hPow.{0, 0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) Nat (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@instHPow.{0, 0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) Nat (@NPow.toPow.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@Monoid.toNPow.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@Semiring.toMonoid.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat ec48127_4474_1_13) ec48127_4474_1_21 (@Finsupp.instAddMonoid.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat Nat.instAddMonoid)))))) (@MvPolynomial.X.{0, 0} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int.instCommSemiring (ec48127_4474_1_244 B K H a)) (ec48127_4474_1_34 B K H a))) (ec48127_4474_1_34 B K H a) (fun (_a : Nat) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_138 (ec48127_4474_1_83 _a (ec48127_4474_1_272 B K H a))) (ec48127_4474_1_278 B K)) (@MvPolynomial.totalDegree_X_pow.{0, 0} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int.instCommSemiring Int.instNontrivial (ec48127_4474_1_244 B K H a) (ec48127_4474_1_34 B K H a)))) (ec48127_4474_1_707 B K H a g)

omit g in
theorem ec48127_4474_1_709 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_553 B K H a) (ec48127_4474_1_278 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @LE.le.trans.{0} Real ec48127_4474_1_14 (ec48127_4474_1_553 B K H a) (ec48127_4474_1_545 B K H a) (ec48127_4474_1_278 B K) (@Iff.mpr (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec48127_4474_1_14) (ec48127_4474_1_553 B K H a) (ec48127_4474_1_545 B K H a)) (@LE.le.{0} Nat instLENat (ec48127_4474_1_552 B K H a) (ec48127_4474_1_544 B K H a)) (@Nat.cast_le.{0} Real ec48127_4474_1_42 Real.partialOrder ec48127_4474_1_38 Real.instZeroLEOneClass (@FloorSemiring.instCharZero.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing)) (ec48127_4474_1_552 B K H a) (ec48127_4474_1_544 B K H a)) (@MvPolynomial.totalDegree_mul.{0, 0} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int.instCommSemiring (ec48127_4474_1_536 B K H a) (ec48127_4474_1_232 B K H a))) (ec48127_4474_1_708 B K H a g)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma degree_mult : a.mult.totalDegree ≤ B ^ 3 * K := by
  exact (@Eq.mpr (@LE.le Real Real.instLE (ec48127_4474_1_16 (ec48127_4474_1_103 B K H a (ec48127_4474_1_41 B K H a))) (ec48127_4474_1_278 B K)) (@LE.le Real Real.instLE (ec48127_4474_1_16 (ec48127_4474_1_103 B K H a (ec48127_4474_1_557 B K H a))) (ec48127_4474_1_278 B K)) (@id (@Eq Prop (@LE.le Real Real.instLE (ec48127_4474_1_16 (ec48127_4474_1_103 B K H a (ec48127_4474_1_41 B K H a))) (ec48127_4474_1_278 B K)) (@LE.le Real Real.instLE (ec48127_4474_1_16 (ec48127_4474_1_103 B K H a (ec48127_4474_1_557 B K H a))) (ec48127_4474_1_278 B K))) (@congrArg (@MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) Prop (ec48127_4474_1_41 B K H a) (ec48127_4474_1_557 B K H a) (fun (_a : @MvPolynomial (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) ↦ @LE.le Real Real.instLE (ec48127_4474_1_16 (ec48127_4474_1_103 B K H a _a)) (ec48127_4474_1_278 B K)) (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.mult.eq_1 B K H a))) (ec48127_4474_1_709 B K H a g))

omit g in
theorem ec48127_5092_1_512 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437

omit g in
theorem ec48127_5092_1_514 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437

omit g in
theorem ec48127_5092_1_517 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437 ec48127_5092_1_108 ec48127_5092_1_437 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437

omit g in
theorem ec48127_5092_1_518 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_108 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437

omit g in
theorem ec48127_5092_1_520 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_5092_1_519

omit g in
theorem ec48127_5092_1_523 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_519 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_519 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_5092_1_519

omit g in
theorem ec48127_5092_1_525 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_519 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_5092_1_519

omit g in
theorem ec48127_5092_1_589 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_585 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_585 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_585 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_5092_1_585

omit g in
theorem ec48127_5092_1_590 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_585 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_585 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_585 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_5092_1_585

omit g in
theorem ec48127_5092_1_594 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_585 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_585 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_5092_1_585

omit g in
theorem ec48127_5092_1_596 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546

omit g in
theorem ec48127_5092_1_597 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546

omit g in
theorem ec48127_5092_1_598 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547

omit g in
theorem ec48127_5092_1_599 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546

omit g in
theorem ec48127_5092_1_600 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547

omit g in
theorem ec48127_5092_1_601 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547

omit g in
theorem ec48127_5092_1_602 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547 ec48127_5092_1_122 ec48127_5092_1_547 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547

omit g in
theorem ec48127_5092_1_603 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546 ec48127_5092_1_99 ec48127_5092_1_546 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546

omit g in
theorem ec48127_5092_1_609 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_605 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec48127_5092_1_605 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_5092_1_605

omit g in
theorem ec48127_5092_1_610 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_5092_1_605

omit g in
theorem ec48127_5092_1_611 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_606 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_606 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_5092_1_606

omit g in
theorem ec48127_5092_1_612 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_605 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_5092_1_605

omit g in
theorem ec48127_5092_1_613 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_606 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_606 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_5092_1_606

omit g in
theorem ec48127_5092_1_719 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) ec48127_5092_1_180 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) (Nat.mul (Nat.succ n) ec48127_5092_1_180) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_5092_1_705 B K H a) ec48127_5092_1_180 Bool.true

omit g in
theorem ec48127_5092_1_729 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437 ec48127_5092_1_62 ec48127_5092_1_378 :=
  ec48127_5092_1_512 ec48127_5092_1_62 ec48127_5092_1_42 ec48127_5092_1_378 ec48127_5092_1_517

omit g in
theorem ec48127_5092_1_757 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547 ec48127_5092_1_60 ec48127_5092_1_487 :=
  ec48127_5092_1_601 ec48127_5092_1_60 ec48127_5092_1_42 ec48127_5092_1_487 ec48127_5092_1_602

omit g in
theorem ec48127_5092_1_758 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546 ec48127_5092_1_47 ec48127_5092_1_486 :=
  ec48127_5092_1_599 ec48127_5092_1_47 ec48127_5092_1_41 ec48127_5092_1_486 ec48127_5092_1_603

omit g in
theorem ec48127_5092_1_761 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec48127_5092_1_108 ec48127_5092_1_437 ec48127_5092_1_22 ec48127_5092_1_264 :=
  ec48127_5092_1_512 ec48127_5092_1_22 ec48127_5092_1_45 ec48127_5092_1_264 ec48127_5092_1_729

omit g in
theorem ec48127_5092_1_769 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_121 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_207 (ec48127_5092_1_756 B K H a)

omit g in
theorem ec48127_5092_1_792 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec48127_5092_1_122 ec48127_5092_1_547 ec48127_5092_1_24 ec48127_5092_1_253 :=
  ec48127_5092_1_601 ec48127_5092_1_24 ec48127_5092_1_384 ec48127_5092_1_253 ec48127_5092_1_757

omit g in
theorem ec48127_5092_1_793 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec48127_5092_1_99 ec48127_5092_1_546 ec48127_5092_1_18 ec48127_5092_1_248 :=
  ec48127_5092_1_599 ec48127_5092_1_18 ec48127_5092_1_384 ec48127_5092_1_248 ec48127_5092_1_758

omit g in
theorem ec48127_5092_1_818 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a)) (ec48127_5092_1_617 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_121 ec48127_5092_1_50) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_768 B K H a ec48127_5092_1_50 (ec48127_5092_1_617 B K H a) (ec48127_5092_1_720 B K H a) (ec48127_5092_1_764 B K H a)

omit g in
theorem ec48127_5092_1_991 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) ec48127_5092_1_180 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_705 B K H a) (Nat.mul (Nat.succ n) ec48127_5092_1_180) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_719 B K H a

omit g in
theorem ec48127_5092_1_993 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_121 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_769 B K H a

omit g in
theorem ec48127_5092_1_995 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_5092_1_121 (ec48127_5092_1_756 B K H a)) (ec48127_5092_1_617 B K H a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_5092_1_121 ec48127_5092_1_50) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_818 B K H a

/-! ## Target -/

/-! ## Lift -/

def adjust (x : a.Axis → ℤ) (t : a.ι → ℤ) : a.Axis → ℤ :=
  fun v => x v + v.elim 0 (fun p => if p.2.val = 0 then t p.1 else 0)

omit g in
lemma decode_adjust (x : a.Axis → ℤ) (t : a.ι → ℤ) (i : a.ι) :
    a.decode (a.adjust x t) (some i) = a.decode x (some i) + t i := by
  have : NeZero (a.len i) := ⟨Nat.succ_ne_zero _⟩
  simp [decode, code, Digits.poly, adjust, add_mul, Finset.sum_add_distrib, ite_mul]

omit g in
@[reducible] noncomputable def ec48127_8529_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817228) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817224) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_8529_1_8

omit g in
@[reducible] noncomputable def ec48127_8529_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817224) ec48127_8529_1_22

omit g in
@[reducible] noncomputable def ec48127_8529_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_35

omit g in
@[reducible] noncomputable def ec48127_8529_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec48127_8529_1_23

omit g in
@[reducible] noncomputable def ec48127_8529_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_8529_1_3

omit g in
@[reducible] noncomputable def ec48127_8529_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_8529_1_26

omit g in
@[reducible] noncomputable def ec48127_8529_1_55 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_8529_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec48127_8529_1_9

omit g in
@[reducible] noncomputable def ec48127_8529_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) ec48127_8529_1_0

omit g in
@[reducible] noncomputable def ec48127_8529_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_8529_1_25

omit g in
@[reducible] noncomputable def ec48127_8529_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_9

omit g in
@[reducible] noncomputable def ec48127_8529_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_12

omit g in
@[reducible] noncomputable def ec48127_8529_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_13

omit g in
@[reducible] noncomputable def ec48127_8529_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817228) ec48127_8529_1_16

omit g in
@[reducible] noncomputable def ec48127_8529_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) ec48127_8529_1_38

omit g in
@[reducible] noncomputable def ec48127_8529_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_8529_1_36

omit g in
@[reducible] noncomputable def ec48127_8529_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_8529_1_29

omit g in
@[reducible] noncomputable def ec48127_8529_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec48127_8529_1_33

omit g in
@[reducible] noncomputable def ec48127_8529_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48127_8529_1_39

omit g in
@[reducible] noncomputable def ec48127_8529_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_8529_1_21

omit g in
@[reducible] noncomputable def ec48127_8529_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_8529_1_18

omit g in
@[reducible] noncomputable def ec48127_8529_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) ec48127_8529_1_37

omit g in
@[reducible] noncomputable def ec48127_8529_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_75

omit g in
@[reducible] noncomputable def ec48127_8529_1_90 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.code B K H a i

omit g in
@[reducible] noncomputable def ec48127_8529_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_8529_1_68

omit g in
@[reducible] noncomputable def ec48127_8529_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_8529_1_52

omit g in
@[reducible] noncomputable def ec48127_8529_1_103 :
    Nat :=
  ec48127_8529_1_80 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_49

omit g in
@[reducible] noncomputable def ec48127_8529_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec48127_8529_1_71

omit g in
@[reducible] noncomputable def ec48127_8529_1_107 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_8529_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec48127_8529_1_59

omit g in
@[reducible] noncomputable def ec48127_8529_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_59

omit g in
@[reducible] noncomputable def ec48127_8529_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) ec48127_8529_1_78

omit g in
@[reducible] noncomputable def ec48127_8529_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_61

omit g in
@[reducible] noncomputable def ec48127_8529_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_62

omit g in
@[reducible] noncomputable def ec48127_8529_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) ec48127_8529_1_65

omit g in
@[reducible] noncomputable def ec48127_8529_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817228) ec48127_8529_1_64

omit g in
@[reducible] noncomputable def ec48127_8529_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_8529_1_47

omit g in
@[reducible] noncomputable def ec48127_8529_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_8529_1_67

omit g in
@[reducible] noncomputable def ec48127_8529_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_8529_1_54

omit g in
@[reducible] noncomputable def ec48127_8529_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_8529_1_57

omit g in
@[reducible] noncomputable def ec48127_8529_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_8529_1_77

omit g in
@[reducible] noncomputable def ec48127_8529_1_128 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (inst : CommSemiring.{0} Int) → @MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int inst → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @MvPolynomial.totalDegree.{0, 0} Int (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a)

omit g in
@[reducible] noncomputable def ec48127_8529_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_8529_1_102

omit g in
@[reducible] noncomputable def ec48127_8529_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec48127_8529_1_106

omit g in
@[reducible] noncomputable def ec48127_8529_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_8529_1_124

omit g in
@[reducible] noncomputable def ec48127_8529_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec48127_8529_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec48127_8529_1_109

omit g in
@[reducible] noncomputable def ec48127_8529_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_8529_1_118

omit g in
@[reducible] noncomputable def ec48127_8529_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_111

omit g in
@[reducible] noncomputable def ec48127_8529_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_112

omit g in
@[reducible] noncomputable def ec48127_8529_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_104

omit g in
@[reducible] noncomputable def ec48127_8529_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

omit g in
@[reducible] noncomputable def ec48127_8529_1_218 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit g in
@[reducible] noncomputable def ec48127_8529_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit g in
@[reducible] noncomputable def ec48127_8529_1_220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g in
@[reducible] noncomputable def ec48127_8529_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3961408123868542474453762048000))

omit g in
@[reducible] noncomputable def ec48127_8529_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit g in
@[reducible] noncomputable def ec48127_8529_1_233 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1980704061011934034615163289600))

omit g in
@[reducible] noncomputable def ec48127_8529_1_235 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_203

omit g in
@[reducible] noncomputable def ec48127_8529_1_237 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit g in
@[reducible] noncomputable def ec48127_8529_1_239 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817224) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817224))

omit g in
@[reducible] noncomputable def ec48127_8529_1_241 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit g in
@[reducible] noncomputable def ec48127_8529_1_244 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000012))

omit g in
@[reducible] noncomputable def ec48127_8529_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817220) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817220))

omit g in
@[reducible] noncomputable def ec48127_8529_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1571029504))

omit g in
@[reducible] noncomputable def ec48127_8529_1_250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817228) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817228) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7817228))

omit g in
@[reducible] noncomputable def ec48127_8529_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12797952))

omit g in
@[reducible] noncomputable def ec48127_8529_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_199

omit g in
@[reducible] noncomputable def ec48127_8529_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65532000124517700))

omit g in
@[reducible] noncomputable def ec48127_8529_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit g in
@[reducible] noncomputable def ec48127_8529_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_198

omit g in
@[reducible] noncomputable def ec48127_8529_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640))

omit g in
@[reducible] noncomputable def ec48127_8529_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit g in
@[reducible] noncomputable def ec48127_8529_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_267

omit g in
@[reducible] noncomputable def ec48127_8529_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_254

omit g in
@[reducible] noncomputable def ec48127_8529_1_315 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_235

omit g in
@[reducible] noncomputable def ec48127_8529_1_331 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_128 B K H a Int.instCommSemiring (ec48127_8529_1_90 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_315

omit g in
@[reducible] noncomputable def ec48127_8529_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_304

omit g in
@[reducible] noncomputable def ec48127_8529_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_301

omit g in
@[reducible] noncomputable def ec48127_8529_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_341

omit g in
@[reducible] noncomputable def ec48127_8529_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_339

omit g in
@[reducible] noncomputable def ec48127_8529_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_344

omit g in
@[reducible] noncomputable def ec48127_8529_1_369 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_17 (ec48127_8529_1_331 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_373 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_369 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_378 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_9) :=
  fun (K : Real) ↦ ec48127_8529_1_55 (ec48127_8529_1_30 K) ec48127_8529_1_218

omit g in
@[reducible] noncomputable def ec48127_8529_1_380 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_9) :=
  fun (B : Real) ↦ ec48127_8529_1_55 (ec48127_8529_1_6 B) ec48127_8529_1_218

omit g in
@[reducible] noncomputable def ec48127_8529_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_356

omit g in
@[reducible] noncomputable def ec48127_8529_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_365

omit g in
@[reducible] noncomputable def ec48127_8529_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_355

omit g in
@[reducible] noncomputable def ec48127_8529_1_388 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_8529_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec48127_8529_1_36 ec48127_8529_1_45 ec48127_8529_1_258

omit g in
@[reducible] noncomputable def ec48127_8529_1_389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_8529_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec48127_8529_1_26 ec48127_8529_1_41 ec48127_8529_1_219

omit g in
@[reducible] noncomputable def ec48127_8529_1_390 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_128 B K H a ec48127_8529_1_108 (ec48127_8529_1_90 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_386

omit g in
@[reducible] noncomputable def ec48127_8529_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_383

omit g in
@[reducible] noncomputable def ec48127_8529_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_381

omit g in
@[reducible] noncomputable def ec48127_8529_1_405 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_17 (ec48127_8529_1_390 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_396

omit g in
@[reducible] noncomputable def ec48127_8529_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_397

omit g in
@[reducible] noncomputable def ec48127_8529_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_394

omit g in
@[reducible] noncomputable def ec48127_8529_1_411 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_13 ec48127_8529_1_146 ec48127_8529_1_233

omit g in
@[reducible] noncomputable def ec48127_8529_1_412 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_8529_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec48127_8529_1_8 ec48127_8529_1_146 ec48127_8529_1_269

omit g in
@[reducible] noncomputable def ec48127_8529_1_414 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_12 ec48127_8529_1_146 ec48127_8529_1_225

omit g in
@[reducible] noncomputable def ec48127_8529_1_415 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_409

omit g in
@[reducible] noncomputable def ec48127_8529_1_421 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_406

omit g in
@[reducible] noncomputable def ec48127_8529_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_407

omit g in
@[reducible] noncomputable def ec48127_8529_1_425 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817220) ec48127_8529_1_0) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817220) ec48127_8529_1_0 (ec48127_8529_1_200 B K) ec48127_8529_1_245

omit g in
@[reducible] noncomputable def ec48127_8529_1_427 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_8529_1_3) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) ec48127_8529_1_3 (ec48127_8529_1_242 B K) ec48127_8529_1_252

omit g in
@[reducible] noncomputable def ec48127_8529_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_421

omit g in
@[reducible] noncomputable def ec48127_8529_1_429 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) ec48127_8529_1_37) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) ec48127_8529_1_37 (ec48127_8529_1_242 B K) ec48127_8529_1_249

omit g in
@[reducible] noncomputable def ec48127_8529_1_431 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_415

omit g in
@[reducible] noncomputable def ec48127_8529_1_432 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_424

omit g in
@[reducible] noncomputable def ec48127_8529_1_442 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec48127_8529_1_33) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) ec48127_8529_1_33 (ec48127_8529_1_283 K J) ec48127_8529_1_244

omit g in
@[reducible] noncomputable def ec48127_8529_1_444 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_59) :=
  fun (B K : Real) ↦ ec48127_8529_1_107 (ec48127_8529_1_6 B) (ec48127_8529_1_378 K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_448 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) (nat_lit 1)) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88) (nat_lit 1) (ec48127_8529_1_413 B K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 88))

omit g in
@[reducible] noncomputable def ec48127_8529_1_450 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_428

omit g in
@[reducible] noncomputable def ec48127_8529_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_432

omit g in
@[reducible] noncomputable def ec48127_8529_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_431

omit g in
@[reducible] noncomputable def ec48127_8529_1_456 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec48127_8529_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec48127_8529_1_67 ec48127_8529_1_44 ec48127_8529_1_388

omit g in
@[reducible] noncomputable def ec48127_8529_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_450

omit g in
@[reducible] noncomputable def ec48127_8529_1_460 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_452

omit g in
@[reducible] noncomputable def ec48127_8529_1_462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_8529_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec48127_8529_1_54 ec48127_8529_1_43 ec48127_8529_1_389

omit g in
@[reducible] noncomputable def ec48127_8529_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_451

omit g in
@[reducible] noncomputable def ec48127_8529_1_466 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec48127_8529_1_171) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec48127_8529_1_171 (@Finsupp.instAddZeroClass.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))

omit g in
@[reducible] noncomputable def ec48127_8529_1_467 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817220) ec48127_8529_1_56 (ec48127_8529_1_425 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_459

omit g in
@[reducible] noncomputable def ec48127_8529_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_465

omit g in
@[reducible] noncomputable def ec48127_8529_1_479 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_460

omit g in
@[reducible] noncomputable def ec48127_8529_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_479

omit g in
@[reducible] noncomputable def ec48127_8529_1_488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_475

omit g in
@[reducible] noncomputable def ec48127_8529_1_491 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_474

omit g in
@[reducible] noncomputable def ec48127_8529_1_492 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487

omit g in
@[reducible] noncomputable def ec48127_8529_1_493 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488

omit g in
@[reducible] noncomputable def ec48127_8529_1_494 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488

omit g in
@[reducible] noncomputable def ec48127_8529_1_495 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487

omit g in
@[reducible] noncomputable def ec48127_8529_1_498 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491

omit g in
@[reducible] noncomputable def ec48127_8529_1_500 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491

omit g in
@[reducible] noncomputable def ec48127_8529_1_501 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_8529_1_52) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) ec48127_8529_1_52 (ec48127_8529_1_30 K) (ec48127_8529_1_427 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_502 :
    Nat :=
  ec48127_8529_1_495 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_503 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec48127_8529_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec48127_8529_1_23 ec48127_8529_1_395 ec48127_8529_1_217

omit g in
@[reducible] noncomputable def ec48127_8529_1_504 :
    Nat :=
  ec48127_8529_1_500 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_505 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec48127_8529_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec48127_8529_1_39 ec48127_8529_1_395 ec48127_8529_1_226

omit g in
@[reducible] noncomputable def ec48127_8529_1_506 :
    Nat :=
  ec48127_8529_1_492 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_507 :
    Nat :=
  ec48127_8529_1_498 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_508 :
    Nat :=
  ec48127_8529_1_494 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_8529_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec48127_8529_1_29 ec48127_8529_1_395 ec48127_8529_1_271

omit g in
@[reducible] noncomputable def ec48127_8529_1_511 :
    Nat :=
  ec48127_8529_1_493 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_512 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_8529_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec48127_8529_1_18 ec48127_8529_1_395 ec48127_8529_1_237

omit g in
@[reducible] noncomputable def ec48127_8529_1_514 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_8529_1_25) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_8529_1_25 (ec48127_8529_1_398 B K) ec48127_8529_1_241

omit g in
@[reducible] noncomputable def ec48127_8529_1_515 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ ec48127_8529_1_185 (ec48127_8529_1_444 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_518 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817228) ec48127_8529_1_16) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817228) ec48127_8529_1_16 (ec48127_8529_1_398 B K) ec48127_8529_1_250

omit g in
@[reducible] noncomputable def ec48127_8529_1_521 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817224) ec48127_8529_1_22) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817224) ec48127_8529_1_22 (ec48127_8529_1_398 B K) ec48127_8529_1_239

omit g in
@[reducible] noncomputable def ec48127_8529_1_522 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_13

omit g in
@[reducible] noncomputable def ec48127_8529_1_524 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_35

omit g in
@[reducible] noncomputable def ec48127_8529_1_525 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_8529_1_511

omit g in
@[reducible] noncomputable def ec48127_8529_1_526 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_12

omit g in
@[reducible] noncomputable def ec48127_8529_1_528 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_8529_1_508

omit g in
@[reducible] noncomputable def ec48127_8529_1_529 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_508

omit g in
@[reducible] noncomputable def ec48127_8529_1_530 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec48127_8529_1_71) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) ec48127_8529_1_71 (ec48127_8529_1_42 K) (ec48127_8529_1_442 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_531 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_35

omit g in
@[reducible] noncomputable def ec48127_8529_1_532 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_504

omit g in
@[reducible] noncomputable def ec48127_8529_1_534 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec48127_8529_1_502

omit g in
@[reducible] noncomputable def ec48127_8529_1_535 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_8529_1_508

omit g in
@[reducible] noncomputable def ec48127_8529_1_536 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_506

omit g in
@[reducible] noncomputable def ec48127_8529_1_537 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec48127_8529_1_507

omit g in
@[reducible] noncomputable def ec48127_8529_1_538 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_12

omit g in
@[reducible] noncomputable def ec48127_8529_1_539 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_8529_1_506

omit g in
@[reducible] noncomputable def ec48127_8529_1_540 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_13

omit g in
@[reducible] noncomputable def ec48127_8529_1_541 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_8529_1_504

omit g in
@[reducible] noncomputable def ec48127_8529_1_542 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_8529_1_504

omit g in
@[reducible] noncomputable def ec48127_8529_1_543 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec48127_8529_1_506

omit g in
@[reducible] noncomputable def ec48127_8529_1_548 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec48127_8529_1_120 ec48127_8529_1_456

omit g in
@[reducible] noncomputable def ec48127_8529_1_551 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_62

omit g in
@[reducible] noncomputable def ec48127_8529_1_554 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @Norm.norm.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@NormedRing.toNorm.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@NormedCommRing.toNormedRing.{0} (@MvPolynomial.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instCommSemiring) (@OAI.NumberTheory.Transcendence.MvPolynomialNorm.instNormedCommRingMvPolynomial_solutions.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) Int Int.instNormedCommRing))) (ec48127_8529_1_90 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_555 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_538

omit g in
@[reducible] noncomputable def ec48127_8529_1_556 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_61

omit g in
@[reducible] noncomputable def ec48127_8529_1_557 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_540

omit g in
@[reducible] noncomputable def ec48127_8529_1_558 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_61

omit g in
@[reducible] noncomputable def ec48127_8529_1_559 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_62

omit g in
@[reducible] noncomputable def ec48127_8529_1_560 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_49

omit g in
@[reducible] noncomputable def ec48127_8529_1_561 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_49

omit g in
@[reducible] noncomputable def ec48127_8529_1_562 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) ec48127_8529_1_38) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88) ec48127_8529_1_38 ec48127_8529_1_146 (ec48127_8529_1_448 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_563 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 495176015252983506361316802559)) ec48127_8529_1_536

omit g in
@[reducible] noncomputable def ec48127_8529_1_564 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16382999892848639)) ec48127_8529_1_529

omit g in
@[reducible] noncomputable def ec48127_8529_1_566 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 990352030967135616320966492159)) ec48127_8529_1_532

omit g in
@[reducible] noncomputable def ec48127_8529_1_567 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_112

omit g in
@[reducible] noncomputable def ec48127_8529_1_568 :
    Nat :=
  Nat.mul (nat_lit 1) ec48127_8529_1_559

omit g in
@[reducible] noncomputable def ec48127_8529_1_569 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_8529_1_551

omit g in
@[reducible] noncomputable def ec48127_8529_1_570 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_104

omit g in
@[reducible] noncomputable def ec48127_8529_1_571 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_111

omit g in
@[reducible] noncomputable def ec48127_8529_1_572 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1571029504) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1571029504) ec48127_8529_1_78) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1571029504) ec48127_8529_1_78 (ec48127_8529_1_200 B K) (ec48127_8529_1_429 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_573 :
    Nat :=
  Nat.mul (nat_lit 1) ec48127_8529_1_558

omit g in
@[reducible] noncomputable def ec48127_8529_1_574 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_111

omit g in
@[reducible] noncomputable def ec48127_8529_1_575 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_104

omit g in
@[reducible] noncomputable def ec48127_8529_1_576 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_112

omit g in
@[reducible] noncomputable def ec48127_8529_1_577 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_8529_1_556

omit g in
@[reducible] noncomputable def ec48127_8529_1_578 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_557

omit g in
@[reducible] noncomputable def ec48127_8529_1_579 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_555

omit g in
@[reducible] noncomputable def ec48127_8529_1_582 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec48127_8529_1_124) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec48127_8529_1_124 ec48127_8529_1_45 ec48127_8529_1_462

omit g in
@[reducible] noncomputable def ec48127_8529_1_583 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec48127_8529_1_50 ec48127_8529_1_503

omit g in
@[reducible] noncomputable def ec48127_8529_1_589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505

omit g in
@[reducible] noncomputable def ec48127_8529_1_590 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_198

omit g in
@[reducible] noncomputable def ec48127_8529_1_591 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_203

omit g in
@[reducible] noncomputable def ec48127_8529_1_594 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_199

omit g in
@[reducible] noncomputable def ec48127_8529_1_595 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_203

omit g in
@[reducible] noncomputable def ec48127_8529_1_596 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_8529_1_575

omit g in
@[reducible] noncomputable def ec48127_8529_1_598 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817224) ec48127_8529_1_48 (ec48127_8529_1_521 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_600 :
    Nat :=
  Nat.mul (nat_lit 1) ec48127_8529_1_570

omit g in
@[reducible] noncomputable def ec48127_8529_1_602 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_199

omit g in
@[reducible] noncomputable def ec48127_8529_1_603 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_198

omit g in
@[reducible] noncomputable def ec48127_8529_1_606 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_267

omit g in
@[reducible] noncomputable def ec48127_8529_1_608 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_267

omit g in
@[reducible] noncomputable def ec48127_8529_1_609 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_254

omit g in
@[reducible] noncomputable def ec48127_8529_1_610 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_235

omit g in
@[reducible] noncomputable def ec48127_8529_1_611 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_35) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_35 (ec48127_8529_1_464 K J) ec48127_8529_1_256

omit g in
@[reducible] noncomputable def ec48127_8529_1_612 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_254

omit g in
@[reducible] noncomputable def ec48127_8529_1_613 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_235

omit g in
@[reducible] noncomputable def ec48127_8529_1_614 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec48127_8529_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec48127_8529_1_68 ec48127_8529_1_43 ec48127_8529_1_510

omit g in
@[reducible] noncomputable def ec48127_8529_1_615 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec48127_8529_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec48127_8529_1_77 ec48127_8529_1_44 ec48127_8529_1_512

omit g in
@[reducible] noncomputable def ec48127_8529_1_616 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_315

omit g in
@[reducible] noncomputable def ec48127_8529_1_618 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_301

omit g in
@[reducible] noncomputable def ec48127_8529_1_620 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12797952) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12797952) ec48127_8529_1_102) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12797952) ec48127_8529_1_102 (ec48127_8529_1_6 B) (ec48127_8529_1_501 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_621 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_301

omit g in
@[reducible] noncomputable def ec48127_8529_1_622 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_304

omit g in
@[reducible] noncomputable def ec48127_8529_1_623 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_304

omit g in
@[reducible] noncomputable def ec48127_8529_1_624 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_315

omit g in
@[reducible] noncomputable def ec48127_8529_1_627 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec48127_8529_1_106) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) ec48127_8529_1_106 (ec48127_8529_1_27 J) (ec48127_8529_1_530 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_628 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_344

omit g in
@[reducible] noncomputable def ec48127_8529_1_629 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_341

omit g in
@[reducible] noncomputable def ec48127_8529_1_631 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_339

omit g in
@[reducible] noncomputable def ec48127_8529_1_632 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_344

omit g in
@[reducible] noncomputable def ec48127_8529_1_633 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_339

omit g in
@[reducible] noncomputable def ec48127_8529_1_634 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_341

omit g in
@[reducible] noncomputable def ec48127_8529_1_636 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_62 ec48127_8529_1_395 ec48127_8529_1_411

omit g in
@[reducible] noncomputable def ec48127_8529_1_637 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_61 ec48127_8529_1_395 ec48127_8529_1_414

omit g in
@[reducible] noncomputable def ec48127_8529_1_639 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec48127_8529_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec48127_8529_1_21 ec48127_8529_1_497 ec48127_8529_1_220

omit g in
@[reducible] noncomputable def ec48127_8529_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_8529_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec48127_8529_1_47 ec48127_8529_1_395 ec48127_8529_1_412

omit g in
@[reducible] noncomputable def ec48127_8529_1_644 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1571029504) ec48127_8529_1_110 (ec48127_8529_1_572 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_646 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_365

omit g in
@[reducible] noncomputable def ec48127_8529_1_647 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_365

omit g in
@[reducible] noncomputable def ec48127_8529_1_648 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_355

omit g in
@[reducible] noncomputable def ec48127_8529_1_649 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_356

omit g in
@[reducible] noncomputable def ec48127_8529_1_651 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_355

omit g in
@[reducible] noncomputable def ec48127_8529_1_653 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_356

omit g in
@[reducible] noncomputable def ec48127_8529_1_656 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_9) :=
  ec48127_8529_1_55 ec48127_8529_1_519 ec48127_8529_1_218

omit g in
@[reducible] noncomputable def ec48127_8529_1_657 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7817228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7817228) ec48127_8529_1_64) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7817228) ec48127_8529_1_64 (ec48127_8529_1_200 B K) (ec48127_8529_1_518 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_658 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec48127_8529_1_57) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec48127_8529_1_57 (ec48127_8529_1_200 B K) (ec48127_8529_1_514 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_660 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_383

omit g in
@[reducible] noncomputable def ec48127_8529_1_661 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_386

omit g in
@[reducible] noncomputable def ec48127_8529_1_662 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_381

omit g in
@[reducible] noncomputable def ec48127_8529_1_663 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_383

omit g in
@[reducible] noncomputable def ec48127_8529_1_665 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_386

omit g in
@[reducible] noncomputable def ec48127_8529_1_666 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_8529_1_174 ec48127_8529_1_582

omit g in
@[reducible] noncomputable def ec48127_8529_1_667 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_381

omit g in
@[reducible] noncomputable def ec48127_8529_1_679 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_397

omit g in
@[reducible] noncomputable def ec48127_8529_1_682 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_396

omit g in
@[reducible] noncomputable def ec48127_8529_1_683 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_394

omit g in
@[reducible] noncomputable def ec48127_8529_1_684 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_397

omit g in
@[reducible] noncomputable def ec48127_8529_1_685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec48127_8529_1_127 ec48127_8529_1_615

omit g in
@[reducible] noncomputable def ec48127_8529_1_686 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_396

omit g in
@[reducible] noncomputable def ec48127_8529_1_688 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_394

omit g in
@[reducible] noncomputable def ec48127_8529_1_689 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec48127_8529_1_99 ec48127_8529_1_614

omit g in
@[reducible] noncomputable def ec48127_8529_1_698 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_409

omit g in
@[reducible] noncomputable def ec48127_8529_1_699 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_409

omit g in
@[reducible] noncomputable def ec48127_8529_1_701 :
    Nat :=
  Nat.mul (nat_lit 2) ec48127_8529_1_684

omit g in
@[reducible] noncomputable def ec48127_8529_1_702 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_113 (ec48127_8529_1_405 B K H a i) (ec48127_8529_1_445 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_703 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_407

omit g in
@[reducible] noncomputable def ec48127_8529_1_704 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639

omit g in
@[reducible] noncomputable def ec48127_8529_1_705 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_406

omit g in
@[reducible] noncomputable def ec48127_8529_1_707 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_282 (ec48127_8529_1_430 K J) (ec48127_8529_1_390 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_708 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_8529_1_679

omit g in
@[reducible] noncomputable def ec48127_8529_1_710 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_407

omit g in
@[reducible] noncomputable def ec48127_8529_1_711 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_406

omit g in
@[reducible] noncomputable def ec48127_8529_1_716 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12797952) ec48127_8529_1_161 (ec48127_8529_1_620 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_717 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_8529_1_705

omit g in
@[reducible] noncomputable def ec48127_8529_1_718 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_702 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_719 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_424

omit g in
@[reducible] noncomputable def ec48127_8529_1_720 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_707 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_723 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_8529_1_699

omit g in
@[reducible] noncomputable def ec48127_8529_1_724 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_421

omit g in
@[reducible] noncomputable def ec48127_8529_1_725 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_421

omit g in
@[reducible] noncomputable def ec48127_8529_1_726 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_415

omit g in
@[reducible] noncomputable def ec48127_8529_1_728 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_424

omit g in
@[reducible] noncomputable def ec48127_8529_1_729 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_415

omit g in
@[reducible] noncomputable def ec48127_8529_1_730 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_8529_1_710

omit g in
@[reducible] noncomputable def ec48127_8529_1_734 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_111) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_111 B ec48127_8529_1_637

omit g in
@[reducible] noncomputable def ec48127_8529_1_735 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_737 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_112) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_112 B ec48127_8529_1_636

omit g in
@[reducible] noncomputable def ec48127_8529_1_739 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_432

omit g in
@[reducible] noncomputable def ec48127_8529_1_741 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_431

omit g in
@[reducible] noncomputable def ec48127_8529_1_743 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_428

omit g in
@[reducible] noncomputable def ec48127_8529_1_744 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec48127_8529_1_126 (ec48127_8529_1_658 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_745 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_432

omit g in
@[reducible] noncomputable def ec48127_8529_1_747 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_8529_1_726

omit g in
@[reducible] noncomputable def ec48127_8529_1_749 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7817228) ec48127_8529_1_116 (ec48127_8529_1_657 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_752 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_428

omit g in
@[reducible] noncomputable def ec48127_8529_1_753 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_431

omit g in
@[reducible] noncomputable def ec48127_8529_1_758 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_8529_1_725

omit g in
@[reducible] noncomputable def ec48127_8529_1_759 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_59) :=
  fun (B : Real) ↦ ec48127_8529_1_107 ec48127_8529_1_519 (ec48127_8529_1_380 B)

omit g in
@[reducible] noncomputable def ec48127_8529_1_760 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_452

omit g in
@[reducible] noncomputable def ec48127_8529_1_761 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_451

omit g in
@[reducible] noncomputable def ec48127_8529_1_762 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec48127_8529_1_59) :=
  ec48127_8529_1_107 ec48127_8529_1_41 ec48127_8529_1_656

omit g in
@[reducible] noncomputable def ec48127_8529_1_763 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_8529_1_741

omit g in
@[reducible] noncomputable def ec48127_8529_1_764 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_450

omit g in
@[reducible] noncomputable def ec48127_8529_1_765 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_451

omit g in
@[reducible] noncomputable def ec48127_8529_1_766 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_452

omit g in
@[reducible] noncomputable def ec48127_8529_1_767 :
    Nat :=
  Nat.mul (nat_lit 65536) ec48127_8529_1_752

omit g in
@[reducible] noncomputable def ec48127_8529_1_768 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_450

omit g in
@[reducible] noncomputable def ec48127_8529_1_769 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_460

omit g in
@[reducible] noncomputable def ec48127_8529_1_771 :
    Nat :=
  ec48127_8529_1_498 ec48127_8529_1_459

omit g in
@[reducible] noncomputable def ec48127_8529_1_772 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_460

omit g in
@[reducible] noncomputable def ec48127_8529_1_773 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_465

omit g in
@[reducible] noncomputable def ec48127_8529_1_774 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_465

omit g in
@[reducible] noncomputable def ec48127_8529_1_775 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_459

omit g in
@[reducible] noncomputable def ec48127_8529_1_777 :
    Nat :=
  ec48127_8529_1_492 ec48127_8529_1_479

omit g in
@[reducible] noncomputable def ec48127_8529_1_779 :
    Nat :=
  ec48127_8529_1_495 ec48127_8529_1_479

omit g in
@[reducible] noncomputable def ec48127_8529_1_780 :
    Nat :=
  ec48127_8529_1_493 ec48127_8529_1_475

omit g in
@[reducible] noncomputable def ec48127_8529_1_781 :
    Nat :=
  ec48127_8529_1_500 ec48127_8529_1_474

omit g in
@[reducible] noncomputable def ec48127_8529_1_782 :
    Nat :=
  ec48127_8529_1_494 ec48127_8529_1_475

omit g in
@[reducible] noncomputable def ec48127_8529_1_783 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 88) ec48127_8529_1_65) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 88) ec48127_8529_1_65 ec48127_8529_1_395 (ec48127_8529_1_562 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_787 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) ec48127_8529_1_118) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) ec48127_8529_1_118 (ec48127_8529_1_283 K J) ec48127_8529_1_642

omit g in
@[reducible] noncomputable def ec48127_8529_1_789 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ ec48127_8529_1_185 (ec48127_8529_1_759 B)

omit g in
@[reducible] noncomputable def ec48127_8529_1_792 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_198) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_198 K (ec48127_8529_1_734 B)

omit g in
@[reducible] noncomputable def ec48127_8529_1_793 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec48127_8529_1_185 ec48127_8529_1_762

omit g in
@[reducible] noncomputable def ec48127_8529_1_797 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_199) :=
  fun (B K : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_199 K (ec48127_8529_1_737 B)

omit g in
@[reducible] noncomputable def ec48127_8529_1_803 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_810 :
    Nat :=
  Nat.add ec48127_8529_1_524 ec48127_8529_1_561

omit g in
@[reducible] noncomputable def ec48127_8529_1_812 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_49) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_49 (ec48127_8529_1_443 K J) (ec48127_8529_1_611 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_813 :
    Nat :=
  Nat.add ec48127_8529_1_569 ec48127_8529_1_539

omit g in
@[reducible] noncomputable def ec48127_8529_1_814 :
    Nat :=
  Nat.add ec48127_8529_1_571 ec48127_8529_1_542

omit g in
@[reducible] noncomputable def ec48127_8529_1_815 :
    Nat :=
  Nat.add ec48127_8529_1_577 ec48127_8529_1_541

omit g in
@[reducible] noncomputable def ec48127_8529_1_816 :
    Nat :=
  Nat.add ec48127_8529_1_567 ec48127_8529_1_543

omit g in
@[reducible] noncomputable def ec48127_8529_1_818 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_822 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_810

omit g in
@[reducible] noncomputable def ec48127_8529_1_824 :
    Nat :=
  Nat.add ec48127_8529_1_603 ec48127_8529_1_542

omit g in
@[reducible] noncomputable def ec48127_8529_1_828 :
    Nat :=
  Nat.add ec48127_8529_1_602 ec48127_8529_1_543

omit g in
@[reducible] noncomputable def ec48127_8529_1_830 :
    Nat :=
  Nat.add ec48127_8529_1_596 ec48127_8529_1_528

omit g in
@[reducible] noncomputable def ec48127_8529_1_832 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_413 B K) (ec48127_8529_1_720 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_833 :
    Nat :=
  ec48127_8529_1_15 ec48127_8529_1_815

omit g in
@[reducible] noncomputable def ec48127_8529_1_834 :
    Nat :=
  ec48127_8529_1_15 ec48127_8529_1_813

omit g in
@[reducible] noncomputable def ec48127_8529_1_838 :
    Nat :=
  Nat.add ec48127_8529_1_525 ec48127_8529_1_613

omit g in
@[reducible] noncomputable def ec48127_8529_1_839 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32767)) ec48127_8529_1_830

omit g in
@[reducible] noncomputable def ec48127_8529_1_840 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_113 (ec48127_8529_1_398 B K) (ec48127_8529_1_707 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_841 :
    Nat :=
  Nat.add ec48127_8529_1_618 ec48127_8529_1_542

omit g in
@[reducible] noncomputable def ec48127_8529_1_842 :
    Nat :=
  Nat.add ec48127_8529_1_622 ec48127_8529_1_543

omit g in
@[reducible] noncomputable def ec48127_8529_1_843 :
    Nat :=
  Nat.add ec48127_8529_1_574 ec48127_8529_1_603

omit g in
@[reducible] noncomputable def ec48127_8529_1_844 :
    Nat :=
  Nat.add ec48127_8529_1_624 ec48127_8529_1_535

omit g in
@[reducible] noncomputable def ec48127_8529_1_845 :
    Nat :=
  Nat.add ec48127_8529_1_576 ec48127_8529_1_602

omit g in
@[reducible] noncomputable def ec48127_8529_1_847 :
    Nat :=
  Nat.add ec48127_8529_1_537 ec48127_8529_1_618

omit g in
@[reducible] noncomputable def ec48127_8529_1_848 :
    Nat :=
  Nat.add ec48127_8529_1_534 ec48127_8529_1_622

omit g in
@[reducible] noncomputable def ec48127_8529_1_849 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_840 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_850 :
    Nat :=
  ec48127_8529_1_4 ec48127_8529_1_838

omit g in
@[reducible] noncomputable def ec48127_8529_1_851 :
    Nat :=
  Nat.add ec48127_8529_1_631 ec48127_8529_1_535

omit g in
@[reducible] noncomputable def ec48127_8529_1_852 :
    Nat :=
  ec48127_8529_1_11 ec48127_8529_1_843

omit g in
@[reducible] noncomputable def ec48127_8529_1_853 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 53687091174)) ec48127_8529_1_847

omit g in
@[reducible] noncomputable def ec48127_8529_1_854 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26843545574)) ec48127_8529_1_848

omit g in
@[reducible] noncomputable def ec48127_8529_1_855 :
    Nat :=
  ec48127_8529_1_11 ec48127_8529_1_845

omit g in
@[reducible] noncomputable def ec48127_8529_1_856 :
    Nat :=
  Nat.add ec48127_8529_1_621 ec48127_8529_1_608

omit g in
@[reducible] noncomputable def ec48127_8529_1_857 :
    Nat :=
  Nat.add ec48127_8529_1_610 ec48127_8529_1_624

omit g in
@[reducible] noncomputable def ec48127_8529_1_858 :
    Nat :=
  Nat.add ec48127_8529_1_623 ec48127_8529_1_609

omit g in
@[reducible] noncomputable def ec48127_8529_1_859 :
    Nat :=
  Nat.add ec48127_8529_1_612 ec48127_8529_1_634

omit g in
@[reducible] noncomputable def ec48127_8529_1_860 :
    Nat :=
  Nat.add ec48127_8529_1_606 ec48127_8529_1_632

omit g in
@[reducible] noncomputable def ec48127_8529_1_861 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_858

omit g in
@[reducible] noncomputable def ec48127_8529_1_862 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_254) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_254 (ec48127_8529_1_310 K J) (ec48127_8529_1_797 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_863 :
    Nat :=
  ec48127_8529_1_4 ec48127_8529_1_857

omit g in
@[reducible] noncomputable def ec48127_8529_1_864 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_267) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_267 (ec48127_8529_1_310 K J) (ec48127_8529_1_792 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_865 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_856

omit g in
@[reducible] noncomputable def ec48127_8529_1_866 :
    Nat :=
  Nat.add ec48127_8529_1_616 ec48127_8529_1_631

omit g in
@[reducible] noncomputable def ec48127_8529_1_867 :
    Nat :=
  Nat.add ec48127_8529_1_662 ec48127_8529_1_600

omit g in
@[reducible] noncomputable def ec48127_8529_1_868 :
    Nat :=
  Nat.add ec48127_8529_1_682 ec48127_8529_1_573

omit g in
@[reducible] noncomputable def ec48127_8529_1_869 :
    Nat :=
  Nat.add ec48127_8529_1_683 ec48127_8529_1_568

omit g in
@[reducible] noncomputable def ec48127_8529_1_870 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_860

omit g in
@[reducible] noncomputable def ec48127_8529_1_871 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_859

omit g in
@[reducible] noncomputable def ec48127_8529_1_873 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638324)) ec48127_8529_1_866

omit g in
@[reducible] noncomputable def ec48127_8529_1_874 :
    Nat :=
  Nat.add ec48127_8529_1_595 ec48127_8529_1_701

omit g in
@[reducible] noncomputable def ec48127_8529_1_875 :
    Nat :=
  Nat.add ec48127_8529_1_522 ec48127_8529_1_769

omit g in
@[reducible] noncomputable def ec48127_8529_1_876 :
    Nat :=
  Nat.add ec48127_8529_1_526 ec48127_8529_1_775

omit g in
@[reducible] noncomputable def ec48127_8529_1_877 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_874

omit g in
@[reducible] noncomputable def ec48127_8529_1_878 :
    Nat :=
  Nat.add ec48127_8529_1_647 ec48127_8529_1_660

omit g in
@[reducible] noncomputable def ec48127_8529_1_879 :
    Nat :=
  Nat.add ec48127_8529_1_782 ec48127_8529_1_531

omit g in
@[reducible] noncomputable def ec48127_8529_1_880 :
    Nat :=
  Nat.add ec48127_8529_1_651 ec48127_8529_1_661

omit g in
@[reducible] noncomputable def ec48127_8529_1_882 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_876

omit g in
@[reducible] noncomputable def ec48127_8529_1_883 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_875

omit g in
@[reducible] noncomputable def ec48127_8529_1_884 :
    Nat :=
  Nat.add ec48127_8529_1_590 ec48127_8529_1_768

omit g in
@[reducible] noncomputable def ec48127_8529_1_885 :
    Nat :=
  Nat.add ec48127_8529_1_594 ec48127_8529_1_766

omit g in
@[reducible] noncomputable def ec48127_8529_1_886 :
    Nat :=
  Nat.add ec48127_8529_1_591 ec48127_8529_1_761

omit g in
@[reducible] noncomputable def ec48127_8529_1_887 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_104) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_104 ec48127_8529_1_395 (ec48127_8529_1_812 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_888 :
    Nat :=
  Nat.add ec48127_8529_1_773 ec48127_8529_1_600

omit g in
@[reducible] noncomputable def ec48127_8529_1_889 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_884

omit g in
@[reducible] noncomputable def ec48127_8529_1_890 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_885

omit g in
@[reducible] noncomputable def ec48127_8529_1_891 :
    Nat :=
  Nat.add ec48127_8529_1_633 ec48127_8529_1_745

omit g in
@[reducible] noncomputable def ec48127_8529_1_892 :
    Nat :=
  Nat.add ec48127_8529_1_684 ec48127_8529_1_703

omit g in
@[reducible] noncomputable def ec48127_8529_1_893 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_891

omit g in
@[reducible] noncomputable def ec48127_8529_1_894 :
    Nat :=
  Nat.add ec48127_8529_1_711 ec48127_8529_1_724

omit g in
@[reducible] noncomputable def ec48127_8529_1_895 :
    Nat :=
  Nat.add ec48127_8529_1_698 ec48127_8529_1_729

omit g in
@[reducible] noncomputable def ec48127_8529_1_898 :
    Nat :=
  Nat.add ec48127_8529_1_780 ec48127_8529_1_649

omit g in
@[reducible] noncomputable def ec48127_8529_1_899 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_301) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_301 (ec48127_8529_1_207 K J) (ec48127_8529_1_864 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_900 :
    Nat :=
  Nat.add ec48127_8529_1_663 ec48127_8529_1_781

omit g in
@[reducible] noncomputable def ec48127_8529_1_901 :
    Nat :=
  Nat.add ec48127_8529_1_665 ec48127_8529_1_777

omit g in
@[reducible] noncomputable def ec48127_8529_1_902 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_304) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_304 (ec48127_8529_1_207 K J) (ec48127_8529_1_862 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_904 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_898

omit g in
@[reducible] noncomputable def ec48127_8529_1_906 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_900

omit g in
@[reducible] noncomputable def ec48127_8529_1_907 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_901

omit g in
@[reducible] noncomputable def ec48127_8529_1_908 :
    Nat :=
  Nat.add ec48127_8529_1_739 ec48127_8529_1_765

omit g in
@[reducible] noncomputable def ec48127_8529_1_909 :
    Nat :=
  Nat.add ec48127_8529_1_833 ec48127_8529_1_566

omit g in
@[reducible] noncomputable def ec48127_8529_1_910 :
    Nat :=
  Nat.add ec48127_8529_1_578 ec48127_8529_1_834

omit g in
@[reducible] noncomputable def ec48127_8529_1_911 :
    Nat :=
  Nat.add ec48127_8529_1_760 ec48127_8529_1_772

omit g in
@[reducible] noncomputable def ec48127_8529_1_912 :
    Nat :=
  Nat.add ec48127_8529_1_764 ec48127_8529_1_771

omit g in
@[reducible] noncomputable def ec48127_8529_1_913 :
    Nat :=
  Nat.add ec48127_8529_1_579 ec48127_8529_1_852

omit g in
@[reducible] noncomputable def ec48127_8529_1_914 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_203) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_203 (ec48127_8529_1_391 K) (ec48127_8529_1_887 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_916 :
    Nat :=
  Nat.add ec48127_8529_1_758 ec48127_8529_1_814

omit g in
@[reducible] noncomputable def ec48127_8529_1_917 :
    Nat :=
  Nat.add ec48127_8529_1_723 ec48127_8529_1_828

omit g in
@[reducible] noncomputable def ec48127_8529_1_918 :
    Nat :=
  Nat.add ec48127_8529_1_747 ec48127_8529_1_816

omit g in
@[reducible] noncomputable def ec48127_8529_1_919 :
    Nat :=
  Nat.add ec48127_8529_1_717 ec48127_8529_1_824

omit g in
@[reducible] noncomputable def ec48127_8529_1_920 :
    Nat :=
  ec48127_8529_1_11 ec48127_8529_1_918

omit g in
@[reducible] noncomputable def ec48127_8529_1_921 :
    Nat :=
  ec48127_8529_1_11 ec48127_8529_1_916

omit g in
@[reducible] noncomputable def ec48127_8529_1_922 :
    Nat :=
  ec48127_8529_1_11 ec48127_8529_1_917

omit g in
@[reducible] noncomputable def ec48127_8529_1_923 :
    Nat :=
  ec48127_8529_1_11 ec48127_8529_1_919

omit g in
@[reducible] noncomputable def ec48127_8529_1_924 :
    Nat :=
  Nat.add ec48127_8529_1_730 ec48127_8529_1_844

omit g in
@[reducible] noncomputable def ec48127_8529_1_925 :
    Nat :=
  Nat.add ec48127_8529_1_708 ec48127_8529_1_851

omit g in
@[reducible] noncomputable def ec48127_8529_1_927 :
    Nat :=
  Nat.add ec48127_8529_1_883 ec48127_8529_1_563

omit g in
@[reducible] noncomputable def ec48127_8529_1_928 :
    Nat :=
  Nat.add ec48127_8529_1_560 ec48127_8529_1_886

omit g in
@[reducible] noncomputable def ec48127_8529_1_929 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74)) ec48127_8529_1_925

omit g in
@[reducible] noncomputable def ec48127_8529_1_930 :
    Nat :=
  ec48127_8529_1_32 ec48127_8529_1_924

omit g in
@[reducible] noncomputable def ec48127_8529_1_931 :
    Nat :=
  Nat.add ec48127_8529_1_763 ec48127_8529_1_842

omit g in
@[reducible] noncomputable def ec48127_8529_1_932 :
    Nat :=
  Nat.add ec48127_8529_1_646 ec48127_8529_1_868

omit g in
@[reducible] noncomputable def ec48127_8529_1_933 :
    Nat :=
  Nat.add ec48127_8529_1_767 ec48127_8529_1_841

omit g in
@[reducible] noncomputable def ec48127_8529_1_934 :
    Nat :=
  Nat.add ec48127_8529_1_653 ec48127_8529_1_867

omit g in
@[reducible] noncomputable def ec48127_8529_1_935 :
    Nat :=
  Nat.add ec48127_8529_1_648 ec48127_8529_1_869

omit g in
@[reducible] noncomputable def ec48127_8529_1_936 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_928

omit g in
@[reducible] noncomputable def ec48127_8529_1_937 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_934

omit g in
@[reducible] noncomputable def ec48127_8529_1_938 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_935

omit g in
@[reducible] noncomputable def ec48127_8529_1_939 :
    Nat :=
  ec48127_8529_1_32 ec48127_8529_1_931

omit g in
@[reducible] noncomputable def ec48127_8529_1_940 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_932

omit g in
@[reducible] noncomputable def ec48127_8529_1_941 :
    Nat :=
  ec48127_8529_1_32 ec48127_8529_1_933

omit g in
@[reducible] noncomputable def ec48127_8529_1_945 :
    Nat :=
  Nat.add ec48127_8529_1_628 ec48127_8529_1_878

omit g in
@[reducible] noncomputable def ec48127_8529_1_946 :
    Nat :=
  Nat.add ec48127_8529_1_629 ec48127_8529_1_880

omit g in
@[reducible] noncomputable def ec48127_8529_1_947 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_946

omit g in
@[reducible] noncomputable def ec48127_8529_1_948 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_945

omit g in
@[reducible] noncomputable def ec48127_8529_1_952 :
    Nat :=
  Nat.add ec48127_8529_1_904 ec48127_8529_1_564

omit g in
@[reducible] noncomputable def ec48127_8529_1_954 :
    Nat :=
  Nat.add ec48127_8529_1_667 ec48127_8529_1_892

omit g in
@[reducible] noncomputable def ec48127_8529_1_955 :
    Nat :=
  Nat.add ec48127_8529_1_719 ec48127_8529_1_888

omit g in
@[reducible] noncomputable def ec48127_8529_1_956 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_954

omit g in
@[reducible] noncomputable def ec48127_8529_1_957 :
    Nat :=
  Nat.add ec48127_8529_1_774 ec48127_8529_1_879

omit g in
@[reducible] noncomputable def ec48127_8529_1_961 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_955

omit g in
@[reducible] noncomputable def ec48127_8529_1_962 :
    Nat :=
  Nat.add ec48127_8529_1_688 ec48127_8529_1_895

omit g in
@[reducible] noncomputable def ec48127_8529_1_963 :
    Nat :=
  Nat.add ec48127_8529_1_686 ec48127_8529_1_894

omit g in
@[reducible] noncomputable def ec48127_8529_1_965 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_957

omit g in
@[reducible] noncomputable def ec48127_8529_1_966 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_962

omit g in
@[reducible] noncomputable def ec48127_8529_1_967 :
    Nat :=
  ec48127_8529_1_14 ec48127_8529_1_963

omit g in
@[reducible] noncomputable def ec48127_8529_1_968 :
    Nat :=
  Nat.add ec48127_8529_1_839 ec48127_8529_1_863

omit g in
@[reducible] noncomputable def ec48127_8529_1_969 :
    Nat :=
  Nat.add ec48127_8529_1_908 ec48127_8529_1_728

omit g in
@[reducible] noncomputable def ec48127_8529_1_970 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_235) :=
  fun (K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_235 ec48127_8529_1_497 (ec48127_8529_1_914 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_971 :
    Nat :=
  Nat.add ec48127_8529_1_855 ec48127_8529_1_861

omit g in
@[reducible] noncomputable def ec48127_8529_1_972 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_969

omit g in
@[reducible] noncomputable def ec48127_8529_1_973 :
    Nat :=
  Nat.add ec48127_8529_1_873 ec48127_8529_1_850

omit g in
@[reducible] noncomputable def ec48127_8529_1_974 :
    Nat :=
  Nat.add ec48127_8529_1_911 ec48127_8529_1_753

omit g in
@[reducible] noncomputable def ec48127_8529_1_975 :
    Nat :=
  Nat.add ec48127_8529_1_912 ec48127_8529_1_743

omit g in
@[reducible] noncomputable def ec48127_8529_1_976 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_975

omit g in
@[reducible] noncomputable def ec48127_8529_1_977 :
    Nat :=
  ec48127_8529_1_34 ec48127_8529_1_974

omit g in
@[reducible] noncomputable def ec48127_8529_1_978 :
    Nat :=
  Nat.add ec48127_8529_1_893 ec48127_8529_1_822

omit g in
@[reducible] noncomputable def ec48127_8529_1_979 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_315) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_315 B (ec48127_8529_1_970 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_983 :
    Nat :=
  Nat.add ec48127_8529_1_889 ec48127_8529_1_882

omit g in
@[reducible] noncomputable def ec48127_8529_1_984 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_339) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_339 K (ec48127_8529_1_979 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_986 :
    Nat :=
  Nat.add ec48127_8529_1_865 ec48127_8529_1_906

omit g in
@[reducible] noncomputable def ec48127_8529_1_987 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_341) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_341 (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_902 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_988 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_344) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_344 (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_899 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_991 :
    Nat :=
  Nat.add ec48127_8529_1_907 ec48127_8529_1_890

omit g in
@[reducible] noncomputable def ec48127_8529_1_992 :
    Nat :=
  Nat.add ec48127_8529_1_854 ec48127_8529_1_938

omit g in
@[reducible] noncomputable def ec48127_8529_1_993 :
    Nat :=
  Nat.add ec48127_8529_1_853 ec48127_8529_1_940

omit g in
@[reducible] noncomputable def ec48127_8529_1_997 :
    Nat :=
  Nat.add ec48127_8529_1_871 ec48127_8529_1_947

omit g in
@[reducible] noncomputable def ec48127_8529_1_998 :
    Nat :=
  Nat.add ec48127_8529_1_909 ec48127_8529_1_913

omit g in
@[reducible] noncomputable def ec48127_8529_1_999 :
    Nat :=
  Nat.add ec48127_8529_1_870 ec48127_8529_1_948

omit g in
@[reducible] noncomputable def ec48127_8529_1_1000 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_356) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_356 (ec48127_8529_1_413 B K) (ec48127_8529_1_984 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1002 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_365) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_365 (ec48127_8529_1_413 B K) (ec48127_8529_1_988 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1003 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_355) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_355 (ec48127_8529_1_413 B K) (ec48127_8529_1_987 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1007 :
    Nat :=
  Nat.add ec48127_8529_1_927 ec48127_8529_1_910

omit g in
@[reducible] noncomputable def ec48127_8529_1_1009 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_381) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_381 (ec48127_8529_1_242 B K) (ec48127_8529_1_1000 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1010 :
    Nat :=
  Nat.add ec48127_8529_1_877 ec48127_8529_1_972

omit g in
@[reducible] noncomputable def ec48127_8529_1_1012 :
    Nat :=
  Nat.add ec48127_8529_1_939 ec48127_8529_1_922

omit g in
@[reducible] noncomputable def ec48127_8529_1_1013 :
    Nat :=
  Nat.add ec48127_8529_1_941 ec48127_8529_1_923

omit g in
@[reducible] noncomputable def ec48127_8529_1_1014 :
    Nat :=
  Nat.add ec48127_8529_1_930 ec48127_8529_1_929

omit g in
@[reducible] noncomputable def ec48127_8529_1_1015 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_397) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_397 (ec48127_8529_1_30 K) (ec48127_8529_1_1009 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1016 :
    Nat :=
  Nat.add ec48127_8529_1_956 ec48127_8529_1_936

omit g in
@[reducible] noncomputable def ec48127_8529_1_1021 :
    Nat :=
  Nat.add ec48127_8529_1_977 ec48127_8529_1_920

omit g in
@[reducible] noncomputable def ec48127_8529_1_1022 :
    Nat :=
  Nat.add ec48127_8529_1_976 ec48127_8529_1_921

omit g in
@[reducible] noncomputable def ec48127_8529_1_1023 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_407) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_407 (ec48127_8529_1_6 B) (ec48127_8529_1_1015 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1024 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_383) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_383 (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_1002 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1025 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_386) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_386 (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_1003 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1026 :
    Nat :=
  Nat.add ec48127_8529_1_965 ec48127_8529_1_961

omit g in
@[reducible] noncomputable def ec48127_8529_1_1027 :
    Nat :=
  Nat.add ec48127_8529_1_952 ec48127_8529_1_968

omit g in
@[reducible] noncomputable def ec48127_8529_1_1031 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_396) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_396 (ec48127_8529_1_242 B K) (ec48127_8529_1_1024 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1032 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_394) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_394 (ec48127_8529_1_242 B K) (ec48127_8529_1_1025 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1033 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_424) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_424 (ec48127_8529_1_283 K J) (ec48127_8529_1_1023 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1034 :
    Nat :=
  Nat.add ec48127_8529_1_973 ec48127_8529_1_978

omit g in
@[reducible] noncomputable def ec48127_8529_1_1035 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_409) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_409 (ec48127_8529_1_30 K) (ec48127_8529_1_1032 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1036 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_406) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_406 (ec48127_8529_1_30 K) (ec48127_8529_1_1031 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1037 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_432) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_432 (ec48127_8529_1_42 K) (ec48127_8529_1_1033 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1038 :
    Nat :=
  Nat.add ec48127_8529_1_966 ec48127_8529_1_992

omit g in
@[reducible] noncomputable def ec48127_8529_1_1039 :
    Nat :=
  Nat.add ec48127_8529_1_967 ec48127_8529_1_993

omit g in
@[reducible] noncomputable def ec48127_8529_1_1040 :
    Nat :=
  Nat.add ec48127_8529_1_971 ec48127_8529_1_991

omit g in
@[reducible] noncomputable def ec48127_8529_1_1041 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_415) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_415 (ec48127_8529_1_6 B) (ec48127_8529_1_1035 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1042 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_421) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_421 (ec48127_8529_1_6 B) (ec48127_8529_1_1036 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1043 :
    Nat :=
  Nat.add ec48127_8529_1_986 ec48127_8529_1_983

omit g in
@[reducible] noncomputable def ec48127_8529_1_1044 :
    Real → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_451) :=
  fun (B K J : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_451 (ec48127_8529_1_27 J) (ec48127_8529_1_1037 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1046 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_431) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_431 (ec48127_8529_1_283 K J) (ec48127_8529_1_1041 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1047 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_428) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_428 (ec48127_8529_1_283 K J) (ec48127_8529_1_1042 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1049 :
    Nat :=
  Nat.add ec48127_8529_1_937 ec48127_8529_1_1026

omit g in
@[reducible] noncomputable def ec48127_8529_1_1050 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_452) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_452 (ec48127_8529_1_42 K) (ec48127_8529_1_1046 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1051 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_450) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_450 (ec48127_8529_1_42 K) (ec48127_8529_1_1047 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1052 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_465) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_465 (ec48127_8529_1_718 B K H a J i) (ec48127_8529_1_1044 B K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1053 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_460) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_460 (ec48127_8529_1_27 J) (ec48127_8529_1_1050 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1054 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_459) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_459 (ec48127_8529_1_27 J) (ec48127_8529_1_1051 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1056 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) ec48127_8529_1_475) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) ec48127_8529_1_475 (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_1052 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1057 :
    Nat :=
  Nat.add ec48127_8529_1_1010 ec48127_8529_1_1014

omit g in
@[reducible] noncomputable def ec48127_8529_1_1058 :
    Nat :=
  Nat.add ec48127_8529_1_999 ec48127_8529_1_1022

omit g in
@[reducible] noncomputable def ec48127_8529_1_1059 :
    Nat :=
  Nat.add ec48127_8529_1_997 ec48127_8529_1_1021

omit g in
theorem ec48127_8529_1_1060 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1061 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)

omit g in
theorem ec48127_8529_1_1062 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)

omit g in
theorem ec48127_8529_1_1063 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)

omit g in
theorem ec48127_8529_1_1064 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65532000124517700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65532000124517700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65532000124517700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)

omit g in
theorem ec48127_8529_1_1068 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_8529_1_1061 B K H a J i)

omit g in
theorem ec48127_8529_1_1069 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_8529_1_1061 B K H a J i)

omit g in
theorem ec48127_8529_1_1072 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_1061 B K H a J i)

omit g in
theorem ec48127_8529_1_1073 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_8529_1_1061 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1074 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) ec48127_8529_1_479) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) ec48127_8529_1_479 (ec48127_8529_1_702 B K H a J i) (ec48127_8529_1_1053 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1075 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) ec48127_8529_1_474) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) ec48127_8529_1_474 (ec48127_8529_1_702 B K H a J i) (ec48127_8529_1_1054 B K H a J i)

omit g in
theorem ec48127_8529_1_1077 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1078 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1079 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)

omit g in
theorem ec48127_8529_1_1080 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)

omit g in
theorem ec48127_8529_1_1081 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)

omit g in
theorem ec48127_8529_1_1082 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)

omit g in
theorem ec48127_8529_1_1083 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)

omit g in
theorem ec48127_8529_1_1084 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)

omit g in
theorem ec48127_8529_1_1085 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3961408123868542474453762048000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3961408123868542474453762048000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3961408123868542474453762048000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 d) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)

omit g in
theorem ec48127_8529_1_1086 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1980704061011934034615163289600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1980704061011934034615163289600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1980704061011934034615163289600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) d t :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)

omit g in
theorem ec48127_8529_1_1087 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1103 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add k l) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1105 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add k l) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_1078 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1107 :
    Nat :=
  Nat.add ec48127_8529_1_998 ec48127_8529_1_1043

omit g in
@[reducible] noncomputable def ec48127_8529_1_1108 :
    Nat :=
  Nat.add ec48127_8529_1_1007 ec48127_8529_1_1040

omit g in
@[reducible] noncomputable def ec48127_8529_1_1111 :
    Nat :=
  Nat.add ec48127_8529_1_1012 ec48127_8529_1_1038

omit g in
@[reducible] noncomputable def ec48127_8529_1_1112 :
    Nat :=
  Nat.add ec48127_8529_1_1013 ec48127_8529_1_1039

omit g in
@[reducible] noncomputable def ec48127_8529_1_1113 :
    Nat :=
  Nat.add ec48127_8529_1_1027 ec48127_8529_1_1034

omit g in
@[reducible] noncomputable def ec48127_8529_1_1114 :
    Nat :=
  Nat.add ec48127_8529_1_1016 ec48127_8529_1_1049

omit g in
@[reducible] noncomputable def ec48127_8529_1_1115 :
    Nat :=
  Nat.add ec48127_8529_1_1059 ec48127_8529_1_1111

omit g in
@[reducible] noncomputable def ec48127_8529_1_1116 :
    Nat :=
  Nat.add ec48127_8529_1_1058 ec48127_8529_1_1112

omit g in
@[reducible] noncomputable def ec48127_8529_1_1117 :
    Nat :=
  Nat.add ec48127_8529_1_1057 ec48127_8529_1_1114

omit g in
theorem ec48127_8529_1_1123 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_475 (ec48127_8529_1_1052 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_475 (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_1052 B K H a J i) (ec48127_8529_1_1062 B K H a J i)

omit g in
theorem ec48127_8529_1_1124 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_479 (ec48127_8529_1_1053 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_479 (ec48127_8529_1_702 B K H a J i) (ec48127_8529_1_1053 B K H a J i) (ec48127_8529_1_1081 B K H a J i)

omit g in
theorem ec48127_8529_1_1125 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_474 (ec48127_8529_1_1054 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_474 (ec48127_8529_1_702 B K H a J i) (ec48127_8529_1_1054 B K H a J i) (ec48127_8529_1_1080 B K H a J i)

omit g in
theorem ec48127_8529_1_1126 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_465 (ec48127_8529_1_1044 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_465 (ec48127_8529_1_718 B K H a J i) (ec48127_8529_1_1044 B K J) (ec48127_8529_1_1123 B K H a J i)

omit g in
theorem ec48127_8529_1_1129 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_460 (ec48127_8529_1_1050 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_460 (ec48127_8529_1_27 J) (ec48127_8529_1_1050 B K H a J i) (ec48127_8529_1_1124 B K H a J i)

omit g in
theorem ec48127_8529_1_1130 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_459 (ec48127_8529_1_1051 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_459 (ec48127_8529_1_27 J) (ec48127_8529_1_1051 B K H a J i) (ec48127_8529_1_1125 B K H a J i)

omit g in
theorem ec48127_8529_1_1131 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_451 (ec48127_8529_1_1037 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_451 (ec48127_8529_1_27 J) (ec48127_8529_1_1037 B K J) (ec48127_8529_1_1126 B K H a J i)

omit g in
theorem ec48127_8529_1_1132 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_450 (ec48127_8529_1_1047 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_450 (ec48127_8529_1_42 K) (ec48127_8529_1_1047 B K H a J i) (ec48127_8529_1_1130 B K H a J i)

omit g in
theorem ec48127_8529_1_1133 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_452 (ec48127_8529_1_1046 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_452 (ec48127_8529_1_42 K) (ec48127_8529_1_1046 B K H a J i) (ec48127_8529_1_1129 B K H a J i)

omit g in
theorem ec48127_8529_1_1134 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_432 (ec48127_8529_1_1033 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_432 (ec48127_8529_1_42 K) (ec48127_8529_1_1033 B K J) (ec48127_8529_1_1131 B K H a J i)

omit g in
theorem ec48127_8529_1_1135 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_431 (ec48127_8529_1_1041 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_431 (ec48127_8529_1_283 K J) (ec48127_8529_1_1041 B K H a J i) (ec48127_8529_1_1133 B K H a J i)

omit g in
theorem ec48127_8529_1_1136 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_428 (ec48127_8529_1_1042 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_428 (ec48127_8529_1_283 K J) (ec48127_8529_1_1042 B K H a J i) (ec48127_8529_1_1132 B K H a J i)

omit g in
theorem ec48127_8529_1_1137 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_424 (ec48127_8529_1_1023 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_424 (ec48127_8529_1_283 K J) (ec48127_8529_1_1023 B K J) (ec48127_8529_1_1134 B K H a J i)

omit g in
theorem ec48127_8529_1_1138 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_415 (ec48127_8529_1_1035 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_415 (ec48127_8529_1_6 B) (ec48127_8529_1_1035 B K H a J i) (ec48127_8529_1_1135 B K H a J i)

omit g in
theorem ec48127_8529_1_1139 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_421 (ec48127_8529_1_1036 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_421 (ec48127_8529_1_6 B) (ec48127_8529_1_1036 B K H a J i) (ec48127_8529_1_1136 B K H a J i)

omit g in
theorem ec48127_8529_1_1140 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_407 (ec48127_8529_1_1015 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_407 (ec48127_8529_1_6 B) (ec48127_8529_1_1015 B K J) (ec48127_8529_1_1137 B K H a J i)

omit g in
theorem ec48127_8529_1_1141 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_406 (ec48127_8529_1_1031 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_406 (ec48127_8529_1_30 K) (ec48127_8529_1_1031 B K H a J i) (ec48127_8529_1_1139 B K H a J i)

omit g in
theorem ec48127_8529_1_1142 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_409 (ec48127_8529_1_1032 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_409 (ec48127_8529_1_30 K) (ec48127_8529_1_1032 B K H a J i) (ec48127_8529_1_1138 B K H a J i)

omit g in
theorem ec48127_8529_1_1143 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_397 (ec48127_8529_1_1009 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_397 (ec48127_8529_1_30 K) (ec48127_8529_1_1009 B K J) (ec48127_8529_1_1140 B K H a J i)

omit g in
theorem ec48127_8529_1_1145 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_394 (ec48127_8529_1_1025 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_394 (ec48127_8529_1_242 B K) (ec48127_8529_1_1025 B K H a J i) (ec48127_8529_1_1142 B K H a J i)

omit g in
theorem ec48127_8529_1_1146 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_396 (ec48127_8529_1_1024 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_396 (ec48127_8529_1_242 B K) (ec48127_8529_1_1024 B K H a J i) (ec48127_8529_1_1141 B K H a J i)

omit g in
theorem ec48127_8529_1_1147 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_381 (ec48127_8529_1_1000 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_381 (ec48127_8529_1_242 B K) (ec48127_8529_1_1000 B K J) (ec48127_8529_1_1143 B K H a J i)

omit g in
theorem ec48127_8529_1_1149 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_383 (ec48127_8529_1_1002 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_383 (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_1002 B K H a J i) (ec48127_8529_1_1146 B K H a J i)

omit g in
theorem ec48127_8529_1_1153 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_386 (ec48127_8529_1_1003 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_386 (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_1003 B K H a J i) (ec48127_8529_1_1145 B K H a J i)

omit g in
theorem ec48127_8529_1_1158 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_356 (ec48127_8529_1_984 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_356 (ec48127_8529_1_413 B K) (ec48127_8529_1_984 B K J) (ec48127_8529_1_1147 B K H a J i)

omit g in
theorem ec48127_8529_1_1166 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_339 (ec48127_8529_1_979 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_339 K (ec48127_8529_1_979 B K J) (ec48127_8529_1_1158 B K H a J i)

omit g in
theorem ec48127_8529_1_1167 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_365 (ec48127_8529_1_988 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_365 (ec48127_8529_1_413 B K) (ec48127_8529_1_988 B K H a J i) (ec48127_8529_1_1149 B K H a J i)

omit g in
theorem ec48127_8529_1_1170 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_355 (ec48127_8529_1_987 B K H a J i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_355 (ec48127_8529_1_413 B K) (ec48127_8529_1_987 B K H a J i) (ec48127_8529_1_1153 B K H a J i)

omit g in
theorem ec48127_8529_1_1181 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_315 (ec48127_8529_1_970 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_315 B (ec48127_8529_1_970 K J) (ec48127_8529_1_1166 B K H a J i)

omit g in
theorem ec48127_8529_1_1187 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_344 (ec48127_8529_1_899 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_344 (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_899 B K J) (ec48127_8529_1_1167 B K H a J i)

omit g in
theorem ec48127_8529_1_1189 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (ec48127_8529_1_849 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 ec48127_8529_1_344) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i ec48127_8529_1_344 (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_899 B K J) (ec48127_8529_1_1167 B K H a J i)

omit g in
theorem ec48127_8529_1_1191 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_341 (ec48127_8529_1_902 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_341 (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_902 B K J) (ec48127_8529_1_1170 B K H a J i)

omit g in
theorem ec48127_8529_1_1192 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (ec48127_8529_1_849 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 ec48127_8529_1_341) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i ec48127_8529_1_341 (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_902 B K J) (ec48127_8529_1_1170 B K H a J i)

omit g in
theorem ec48127_8529_1_1197 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_235 (ec48127_8529_1_914 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_235 ec48127_8529_1_497 (ec48127_8529_1_914 K J) (ec48127_8529_1_1181 B K H a J i)

omit g in
theorem ec48127_8529_1_1201 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_301 (ec48127_8529_1_864 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_301 (ec48127_8529_1_207 K J) (ec48127_8529_1_864 B K J) (ec48127_8529_1_1187 B K H a J i)

omit g in
theorem ec48127_8529_1_1203 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (ec48127_8529_1_207 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 ec48127_8529_1_304) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i ec48127_8529_1_304 (ec48127_8529_1_207 K J) (ec48127_8529_1_862 B K J) (ec48127_8529_1_1191 B K H a J i)

omit g in
theorem ec48127_8529_1_1205 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_304 (ec48127_8529_1_862 B K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_304 (ec48127_8529_1_207 K J) (ec48127_8529_1_862 B K J) (ec48127_8529_1_1191 B K H a J i)

omit g in
theorem ec48127_8529_1_1216 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_203 (ec48127_8529_1_887 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_203 (ec48127_8529_1_391 K) (ec48127_8529_1_887 K J) (ec48127_8529_1_1197 B K H a J i)

omit g in
theorem ec48127_8529_1_1222 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_310 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 ec48127_8529_1_267) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i ec48127_8529_1_267 (ec48127_8529_1_310 K J) (ec48127_8529_1_792 B K) (ec48127_8529_1_1201 B K H a J i)

omit g in
theorem ec48127_8529_1_1223 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_310 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 ec48127_8529_1_254) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i ec48127_8529_1_254 (ec48127_8529_1_310 K J) (ec48127_8529_1_797 B K) (ec48127_8529_1_1205 B K H a J i)

omit g in
theorem ec48127_8529_1_1231 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_104 (ec48127_8529_1_812 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_104 ec48127_8529_1_395 (ec48127_8529_1_812 K J) (ec48127_8529_1_1216 B K H a J i)

omit g in
theorem ec48127_8529_1_1233 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) ec48127_8529_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 ec48127_8529_1_104) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i ec48127_8529_1_104 ec48127_8529_1_395 (ec48127_8529_1_812 K J) (ec48127_8529_1_1216 B K H a J i)

omit g in
theorem ec48127_8529_1_1243 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_849 B K H a J i) ec48127_8529_1_634 → @LT.lt.{0} Real Real.instLT (ec48127_8529_1_310 K J) (ec48127_8529_1_849 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_612 ec48127_8529_1_634) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1103 B K H a J i (ec48127_8529_1_310 K J) (ec48127_8529_1_849 B K H a J i) ec48127_8529_1_612 ec48127_8529_1_634 (ec48127_8529_1_1223 B K H a J i)

omit g in
theorem ec48127_8529_1_1245 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_8529_1_395) (Nat.mul (nat_lit 1) ec48127_8529_1_570) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1072 B K H a J i ec48127_8529_1_395 ec48127_8529_1_570 (nat_lit 1) (ec48127_8529_1_1233 B K H a J i)

omit g in
theorem ec48127_8529_1_1248 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i) ec48127_8529_1_49 (ec48127_8529_1_611 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1063 B K H a J i ec48127_8529_1_49 (ec48127_8529_1_443 K J) (ec48127_8529_1_611 K J) (ec48127_8529_1_1231 B K H a J i)

omit g in
theorem ec48127_8529_1_1269 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (ec48127_8529_1_464 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 ec48127_8529_1_35) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i ec48127_8529_1_35 (ec48127_8529_1_464 K J) ec48127_8529_1_256 (ec48127_8529_1_1248 B K H a J i)

omit g in
theorem ec48127_8529_1_1272 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_702 B K H a J i))) (Nat.mul (nat_lit 2) ec48127_8529_1_779) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (Nat.add (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec48127_8529_1_779) ec48127_8529_1_622)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) s → @LE.le.{0} Real Real.instLE (ec48127_8529_1_207 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_702 B K H a J i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) (ec48127_8529_1_207 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_702 B K H a J i)) ec48127_8529_1_622 (Nat.mul (nat_lit 2) ec48127_8529_1_779) (ec48127_8529_1_1203 B K H a J i)

omit g in
theorem ec48127_8529_1_1334 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_464 K J)) (Nat.add ec48127_8529_1_782 ec48127_8529_1_531) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1069 B K H a J i (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_464 K J) ec48127_8529_1_782 ec48127_8529_1_531 (ec48127_8529_1_1060 B K H a J i ec48127_8529_1_475 (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_1052 B K H a J i) (ec48127_8529_1_1062 B K H a J i)) (ec48127_8529_1_1269 B K H a J i)

omit g in
theorem ec48127_8529_1_1336 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (Nat.add (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec48127_8529_1_779) ec48127_8529_1_622)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) s → @LE.le.{0} Real Real.instLE (ec48127_8529_1_207 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_702 B K H a J i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1272 B K H a J i (ec48127_8529_1_1087 B K H a J i (ec48127_8529_1_702 B K H a J i) ec48127_8529_1_779 (nat_lit 2) (ec48127_8529_1_1083 B K H a J i ec48127_8529_1_479 (ec48127_8529_1_702 B K H a J i) (ec48127_8529_1_1053 B K H a J i) (ec48127_8529_1_1081 B K H a J i)))

omit g in
theorem ec48127_8529_1_1337 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (Nat.add (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) (Nat.mul (Nat.succ (nat_lit 26843545599)) (Nat.add (Nat.mul (nat_lit 2) ec48127_8529_1_779) ec48127_8529_1_622)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) s → @LE.le.{0} Real Real.instLE (ec48127_8529_1_207 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_702 B K H a J i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1336 B K H a J i (nat_lit 26843545599)

omit g in
theorem ec48127_8529_1_1338 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) s → @LE.le.{0} Real Real.instLE (ec48127_8529_1_207 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_702 B K H a J i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1337 B K H a J i (@Eq.refl.{1} Bool Bool.true)

omit g in
theorem ec48127_8529_1_1339 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (Nat.add ec48127_8529_1_1108 ec48127_8529_1_1115) Bool.true → @LE.le.{0} Real Real.instLE (ec48127_8529_1_207 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_8529_1_702 B K H a J i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1338 B K H a J i Bool.true

omit g in
theorem ec48127_8529_1_1350 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_718 B K H a J i) ec48127_8529_1_404) (Nat.add ec48127_8529_1_773 ec48127_8529_1_600) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1069 B K H a J i (ec48127_8529_1_718 B K H a J i) ec48127_8529_1_404 ec48127_8529_1_773 ec48127_8529_1_600 (ec48127_8529_1_1060 B K H a J i ec48127_8529_1_465 (ec48127_8529_1_718 B K H a J i) (ec48127_8529_1_1044 B K J) (ec48127_8529_1_1123 B K H a J i)) (ec48127_8529_1_1245 B K H a J i)

omit g in
theorem ec48127_8529_1_1378 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_718 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_464 K J)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_774 ec48127_8529_1_879) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1073 B K H a J i (ec48127_8529_1_718 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_373 B K H a i) (ec48127_8529_1_464 K J)) ec48127_8529_1_774 ec48127_8529_1_879 (ec48127_8529_1_1064 B K H a J i ec48127_8529_1_465 (ec48127_8529_1_718 B K H a J i) (ec48127_8529_1_1044 B K J) (ec48127_8529_1_1123 B K H a J i)) (ec48127_8529_1_1334 B K H a J i)

omit g in
theorem ec48127_8529_1_1397 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (ec48127_8529_1_283 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_718 B K H a J i) ec48127_8529_1_404) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_719 ec48127_8529_1_888) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1068 B K H a J i (ec48127_8529_1_283 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_718 B K H a J i) ec48127_8529_1_404) ec48127_8529_1_719 ec48127_8529_1_888 (ec48127_8529_1_1064 B K H a J i ec48127_8529_1_424 (ec48127_8529_1_283 K J) (ec48127_8529_1_1023 B K J) (ec48127_8529_1_1134 B K H a J i)) (ec48127_8529_1_1350 B K H a J i)

omit g in
theorem ec48127_8529_1_1398 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_310 K J) (ec48127_8529_1_849 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_612 ec48127_8529_1_634) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1243 B K H a J i (ec48127_8529_1_1192 B K H a J i)

omit g in
@[reducible] noncomputable def ec48127_8529_1_1576 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_702 B K H a J i

omit g in
@[reducible] noncomputable def ec48127_8529_1_1578 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Real → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_840 B K H a J i

omit g in
@[reducible] noncomputable def ec48127_9062_1_65 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.len B K H a

omit g in
@[reducible] noncomputable def ec48127_9062_1_79 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.decode B K H a x

omit g in
@[reducible] noncomputable def ec48127_9062_1_88 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Option.some.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)

omit g in
@[reducible] noncomputable def ec48127_9062_1_316 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec48127_9062_1_296 (x v)

omit g in
@[reducible] noncomputable def ec48127_9062_1_329 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Sigma.fst.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_9062_1_332 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (fst : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_65 B K H a fst) → @Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Sigma.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_9062_1_333 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (self : @Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Fin (ec48127_9062_1_65 B K H a (@Sigma.fst.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) self)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Sigma.snd.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)

omit g in
@[reducible] noncomputable def ec48127_9062_1_340 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Option.some.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i))

omit g in
@[reducible] noncomputable def ec48127_9062_1_350 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Int → ((@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Int) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ @Option.elim.{0, 1} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) Int

omit g in
@[reducible] noncomputable def ec48127_9062_1_787 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (p : @Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) ↦ @ite.{1} Int (@Eq.{1} Nat (@Fin.val (ec48127_9062_1_65 B K H a (ec48127_9062_1_329 B K H a p)) (ec48127_9062_1_333 B K H a p)) ec48127_9062_1_51) (instDecidableEqNat (@Fin.val (ec48127_9062_1_65 B K H a (ec48127_9062_1_329 B K H a p)) (ec48127_9062_1_333 B K H a p)) ec48127_9062_1_51) (ec48127_9062_1_111 (z (ec48127_9062_1_88 B K H a (ec48127_9062_1_329 B K H a p))) (ec48127_9062_1_79 B K H a x (ec48127_9062_1_88 B K H a (ec48127_9062_1_329 B K H a p)))) ec48127_9062_1_45

omit g in
@[reducible] noncomputable def ec48127_9062_1_814 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec48127_9062_1_350 B K H a v ec48127_9062_1_45 (ec48127_9062_1_787 B K H a x z)

omit g in
@[reducible] noncomputable def ec48127_9062_1_819 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec48127_9062_1_296 (ec48127_9062_1_814 B K H a x z v)

omit g in
@[reducible] noncomputable def ec48127_9062_1_820 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) ↦ ec48127_9062_1_350 B K H a (@Option.none.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i))) ec48127_9062_1_45 (ec48127_9062_1_787 B K H a x z)

omit g in
@[reducible] noncomputable def ec48127_9062_1_829 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (v : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a) ↦ ec48127_9062_1_97 (ec48127_9062_1_316 B K H a x v) (ec48127_9062_1_819 B K H a x z v)

omit g in
@[reducible] noncomputable def ec48127_9062_1_970 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_9062_1_329 B K H a

omit g in
@[reducible] noncomputable def ec48127_9062_1_971 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_9062_1_65 B K H a

omit g in
@[reducible] noncomputable def ec48127_9062_1_972 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Int → ((@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Int) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_9062_1_350 B K H a

omit g in
@[reducible] noncomputable def ec48127_9062_1_973 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (self : @Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Fin (ec48127_9062_1_65 B K H a (@Sigma.fst.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) self)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_9062_1_333 B K H a

omit g in
@[reducible] noncomputable def ec48127_9062_1_974 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_9062_1_88 B K H a

omit g in
@[reducible] noncomputable def ec48127_9062_1_975 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Option.{0} (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_9062_1_340 B K H a

omit g in
@[reducible] noncomputable def ec48127_9062_1_976 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (fst : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_65 B K H a fst) → @Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_9062_1_332 B K H a

omit g in
@[reducible] noncomputable def ec48127_9062_1_977 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) ↦ ec48127_9062_1_79 B K H a x

omit g in
@[reducible] noncomputable def ec48127_9062_1_978 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) ↦ ec48127_9062_1_787 B K H a x z

omit g in
@[reducible] noncomputable def ec48127_9062_1_980 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_9062_1_971 B K H a

omit g in
@[reducible] noncomputable def ec48127_9062_1_981 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → @Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_976 B K H a i j

omit g in
@[reducible] noncomputable def ec48127_9062_1_982 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (@Sigma.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) fun (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) ↦ Fin (ec48127_9062_1_65 B K H a i)) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) ↦ ec48127_9062_1_978 B K H a x z

omit g in
@[reducible] noncomputable def ec48127_9062_1_983 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_970 B K H a (ec48127_9062_1_981 B K H a i j)

omit g in
@[reducible] noncomputable def ec48127_9062_1_984 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_974 B K H a (ec48127_9062_1_983 B K H a i j)

omit g in
@[reducible] noncomputable def ec48127_9062_1_985 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ z (ec48127_9062_1_984 B K H a i j)

omit g in
@[reducible] noncomputable def ec48127_9062_1_986 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_296 (ec48127_9062_1_985 B K H a z i j)

omit g in
@[reducible] noncomputable def ec48127_9062_1_987 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_977 B K H a x (ec48127_9062_1_984 B K H a i j)

omit g in
@[reducible] noncomputable def ec48127_9062_1_988 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_296 (ec48127_9062_1_987 B K H a x i j)

omit g in
@[reducible] noncomputable def ec48127_9062_1_989 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_972 B K H a (ec48127_9062_1_975 B K H a (ec48127_9062_1_981 B K H a i j)) ec48127_9062_1_45 (ec48127_9062_1_982 B K H a x z)

omit g in
@[reducible] noncomputable def ec48127_9062_1_990 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Nat :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ @Fin.val (ec48127_9062_1_980 B K H a (ec48127_9062_1_983 B K H a i j)) (ec48127_9062_1_973 B K H a (ec48127_9062_1_981 B K H a i j))

omit g in
@[reducible] noncomputable def ec48127_9062_1_991 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → (j : Fin (ec48127_9062_1_971 B K H a i)) → Decidable (@Eq.{1} Nat (ec48127_9062_1_990 B K H a i j) ec48127_9062_1_51) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ instDecidableEqNat (ec48127_9062_1_990 B K H a i j) ec48127_9062_1_51

omit g in
@[reducible] noncomputable def ec48127_9062_1_992 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_111 (ec48127_9062_1_985 B K H a z i j) (ec48127_9062_1_987 B K H a x i j)

omit g in
@[reducible] noncomputable def ec48127_9062_1_993 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_296 (ec48127_9062_1_992 B K H a x z i j)

omit g in
@[reducible] noncomputable def ec48127_9062_1_994 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ @ite.{1} Int (@Eq.{1} Nat (ec48127_9062_1_990 B K H a i j) ec48127_9062_1_51) (ec48127_9062_1_991 B K H a i j) (ec48127_9062_1_992 B K H a x z i j) ec48127_9062_1_45

omit g in
@[reducible] noncomputable def ec48127_9062_1_995 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_296 (ec48127_9062_1_994 B K H a x z i j)

omit g in
theorem ec48127_9062_1_996 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) {a₂ : Int} (f : Int → Real), @Eq.{1} Int (ec48127_9062_1_994 B K H a x z i j) a₂ → @Eq.{1} Real (f (ec48127_9062_1_994 B K H a x z i j)) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ @congrArg.{1, 1} Int Real (ec48127_9062_1_994 B K H a x z i j)

omit g in
theorem ec48127_9062_1_997 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) {a₂ : Real} (f : Real → Real → Prop), @Eq.{1} Real (ec48127_9062_1_995 B K H a x z i j) a₂ → @Eq.{1} (Real → Prop) (f (ec48127_9062_1_995 B K H a x z i j)) (f a₂) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ @congrArg.{1, 1} Real (Real → Prop) (ec48127_9062_1_995 B K H a x z i j)

omit g in
theorem ec48127_9062_1_998 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) {g : Real → Prop}, @Eq.{1} (Real → Prop) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j)) g → ∀ (a_1 : Real), @Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j) a_1) (g a_1) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ @congrFun'.{1, 1} Real Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j))

omit g in
theorem ec48127_9062_1_999 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) {β : Prop}, @Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j) (ec48127_9062_1_979 K J)) β → β → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j) (ec48127_9062_1_979 K J) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (J : Real) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec48127_9062_1_995 B K H a x z i j) (ec48127_9062_1_979 K J))

omit g in
@[reducible] noncomputable def ec48127_9062_1_1002 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_984 B K H a i j

omit g in
@[reducible] noncomputable def ec48127_9062_1_1003 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_985 B K H a z i j

omit g in
@[reducible] noncomputable def ec48127_9062_1_1004 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_987 B K H a x i j

omit g in
@[reducible] noncomputable def ec48127_9062_1_1005 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_986 B K H a z i j

omit g in
@[reducible] noncomputable def ec48127_9062_1_1006 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_988 B K H a x i j

omit g in
@[reducible] noncomputable def ec48127_9062_1_1007 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Real :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_993 B K H a x z i j

omit g in
@[reducible] noncomputable def ec48127_9062_1_1008 :
    (B K H : Real) → (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) → (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) → (Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) → (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Fin (ec48127_9062_1_971 B K H a i) → Int :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (x : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.Axis B K H a → Int) (z : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) → Int) (i : @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a) (j : Fin (ec48127_9062_1_971 B K H a i)) ↦ ec48127_9062_1_992 B K H a x z i j

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_NumberFieldLaws
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number field laws

The laws are expressed in terms of the primitive operations. The
proofs of transfer are in `NumberFieldTransfer`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

namespace Cost
export CostLaws (ext zero_apply add_apply neg_apply sub_apply smul_apply sup_apply inf_apply
  le_iff lt_iff)
end Cost

export MeanLaws (mean_add mean_smul mean_mono mean_logAbs mean_arch internal_cost_lt)

namespace Place
export PrimeLaws (prime_eq_zero_iff two_le_prime logAbs_prime logAbs_ofNat_zero)
end Place

export HeightLaws (degree_pos ratHom_apply height_nonneg height_zero height_one height_neg
  height_inv height_mul_le height_add_le)

variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

namespace Hom
export NFHom (map_zero map_one map_add map_mul prime_comap pull_apply mean_pull height_map)
end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end


