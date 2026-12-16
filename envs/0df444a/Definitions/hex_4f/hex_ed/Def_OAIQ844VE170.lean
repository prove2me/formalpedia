-- Prove2me | Definitions.hex_4f.hex_ed.Def_OAIQ844VE170
-- name    : OAIQ844VE170
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:05:06.050079+00:00
-- url     : https://prove2.me/theorems/4fed9527-12cd-5348-b164-b29de3c478ee
-- title:
--   Definitions bundle OAIQ844VE170 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 412 declarations of OpenAI's Lean: 133 definitions and 279 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_115`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_174`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_214`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_215`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_238`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_240`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_246`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_254`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_264`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_265`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_268`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_269`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_271`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_283`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_284`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_286`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_287`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_307`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_309`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_313`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_321`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_323`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_326`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_327`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_328`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_330`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_333`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_335`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_338`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_343`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_356`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_368`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_372`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_373` and 93 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean), [`EffectiveVojta_Jacobian_TargetLabel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetLabel.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE147` and `OAIQ844VE148` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE188` and `OAIQ844VE189`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6e.hex_93.Def_OAIQ844VE147
import Definitions.hex_8c.hex_be.Def_OAIQ844VE148

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small lifts of labels

Given a valid point u and a prime ℓ not dividing Z(x), reduce the x
(and the t) entries mod ℓ^(m+1) and lift to representatives of small
size. At this new x', the values N(x')/Z(x') needn't be integers.
This is the reason for the homogenizing entry w: we can lift it to a
multiple of Z(x'), so that w'·N(x')/Z(x') is integral.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open MvPolynomial
open Real (exp log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n r : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_42 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → (I → Int) → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.z I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_55 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_97 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_23 (ec23433_2402_1_55 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_104 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.label I A C ec_h0 ec_h1 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_115 :
    (I A : Type) → Fintype.{0} I → DecidableEq.{1} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h1 : DecidableEq.{1} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec23433_2402_1_104 I A ec_h0 ec_h1 ec_h2 C u

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_121 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ ec23433_2402_1_42 I A C (ec23433_2402_1_52 I A u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_125 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_97 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_134 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_97 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_174 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23433_2402_1_134 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_176 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec23433_2402_1_134 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_182 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23433_2402_1_134 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_214 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_97 I A C) ec23433_2402_1_119

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_215 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec23433_2402_1_55 I A C) ec23433_2402_1_78

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_238 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_184 (ec23433_2402_1_97 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_240 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_23 (ec23433_2402_1_215 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_246 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_240 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_254 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec23433_2402_1_19) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec23433_2402_1_19 (ec23433_2402_1_97 I A C) ec23433_2402_1_178

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_264 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_25 (ec23433_2402_1_240 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_265 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_238 I A C ec23433_2402_1_64

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_268 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_238 I A C ec23433_2402_1_76

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_269 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_238 I A C ec23433_2402_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_271 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec23433_2402_1_240 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_283 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_269 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_284 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_268 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_286 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_265 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_287 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_269 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_307 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Nat :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) ℓ (ec23433_2402_1_215 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_309 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → CommRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ZMod.commRing (ec23433_2402_1_307 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_313 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_92 (ec23433_2402_1_240 I A C) (ec23433_2402_1_74 ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_321 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Mul.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) → HMul.{0, 0, 0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ZMod (ec23433_2402_1_307 I A C ℓ)) (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @instHMul.{0} (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_323 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → AddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) → IntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @AddGroupWithOne.toIntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_326 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → IntCast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @Int.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_327 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @id.{1} (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_328 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → MulZeroClass.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) → Zero.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @MulZeroClass.toZero.{0} (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_330 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Zero.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) → OfNat.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (nat_lit 0) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @Zero.toOfNat0.{0} (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_333 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ Real.exp (ec23433_2402_1_313 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_335 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → OfNat.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (nat_lit 0) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @OfNat.ofNat.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_338 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_33 (ec23433_2402_1_307 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_343 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_313 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_356 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_184 (Real.exp (ec23433_2402_1_74 ℓ)) (ec23433_2402_1_215 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec23433_2402_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec23433_2402_1_26 ec23433_2402_1_236 ec23433_2402_1_165

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_372 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23433_2402_1_27) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_63 ec23433_2402_1_119 (ec23433_2402_1_264 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_373 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_1 ec23433_2402_1_253 ec23433_2402_1_168

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_374 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec23433_2402_1_8) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec23433_2402_1_8 ec23433_2402_1_119 (ec23433_2402_1_271 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_375 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_0 ec23433_2402_1_253 ec23433_2402_1_155

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_377 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23433_2402_1_59) :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_106 (ec23433_2402_1_192 r ℓ) (ec23433_2402_1_217 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_381 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_18 ec23433_2402_1_253 ec23433_2402_1_167

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_390 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_140 (ec23433_2402_1_307 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_392 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec23433_2402_1_57) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) ec23433_2402_1_57 ec23433_2402_1_119 (ec23433_2402_1_254 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_405 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_159 (ec23433_2402_1_307 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_419 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_284 I A C) (ec23433_2402_1_204 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_421 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_287 I A C) (ec23433_2402_1_204 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_422 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_286 I A C) (ec23433_2402_1_204 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_424 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Int :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_47 (ec23433_2402_1_13 (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int (@Semiring.toMonoid.{0} Int Int.instSemiring)))) (ec23433_2402_1_159 ℓ) (ec23433_2402_1_215 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec23433_2402_1_77 ec23433_2402_1_368

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_427 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_45 (ec23433_2402_1_34 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real Real.semiring)))) (ec23433_2402_1_186 ℓ) (ec23433_2402_1_215 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_437 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_92 (ec23433_2402_1_265 I A C) (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_438 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_92 (ec23433_2402_1_238 I A C (@OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))) (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_439 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_92 (ec23433_2402_1_268 I A C) (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_440 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_92 (ec23433_2402_1_269 I A C) (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_446 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ Real.exp (ec23433_2402_1_440 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_448 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ Real.exp (ec23433_2402_1_438 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_456 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_136 (ec23433_2402_1_377 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_457 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23433_2402_1_437 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_458 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_439 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_459 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_440 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_460 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_437 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_463 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_440 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_473 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec23433_2402_1_102 (ec23433_2402_1_392 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_480 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_67) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_67 ec23433_2402_1_248 (ec23433_2402_1_239 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_489 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec23433_2402_1_439 I A C r ℓ) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_498 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23433_2402_1_59) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_106 (ec23433_2402_1_97 I A C) (ec23433_2402_1_372 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_504 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec23433_2402_1_71) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec23433_2402_1_71 (ec23433_2402_1_97 I A C) (ec23433_2402_1_374 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_525 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_66) :=
  fun (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_66 (ec23433_2402_1_204 r ℓ) ec23433_2402_1_381

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_528 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23433_2402_1_101 (ec23433_2402_1_504 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_529 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec23433_2402_1_136 (ec23433_2402_1_498 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_536 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_98) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_98 ec23433_2402_1_54 (ec23433_2402_1_480 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_537 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Ring.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @CommRing.toRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_549 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23433_2402_1_460 I A C r ℓ) ec23433_2402_1_260

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_557 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_146) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_146 ec23433_2402_1_56 (ec23433_2402_1_536 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_561 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_90) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_90 (ec23433_2402_1_134 I A C) (ec23433_2402_1_525 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_598 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_69) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_69 (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_375

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_600 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_79) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_79 (ec23433_2402_1_458 I A C r ℓ) ec23433_2402_1_373

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_602 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → HMul.{0, 0, 0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ZMod (ec23433_2402_1_307 I A C ℓ)) (ZMod (ec23433_2402_1_307 I A C ℓ)) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @HMul.hMul.{0, 0, 0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ZMod (ec23433_2402_1_307 I A C ℓ)) (ZMod (ec23433_2402_1_307 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_607 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_157) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_157 ec23433_2402_1_49 (ec23433_2402_1_557 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_608 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → NonAssocRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @NonAssocCommRing.toNonAssocRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toNonAssocCommRing.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_609 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → AddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @Ring.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_537 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_610 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Semiring.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @CommSemiring.toSemiring.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@CommRing.toCommSemiring.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_309 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_622 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_93 (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_440 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_658 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → AddGroup.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @AddGroupWithOne.toAddGroup.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_609 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_659 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Monoid.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @Semiring.toMonoid.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_610 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_660 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → MonoidWithZero.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @Semiring.toMonoidWithZero.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_610 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_663 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_99) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_99 (ec23433_2402_1_284 I A C) (ec23433_2402_1_600 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_664 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_103) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_103 (ec23433_2402_1_284 I A C) (ec23433_2402_1_598 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_669 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_133) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_133 (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_561 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_675 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec23433_2402_1_24) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec23433_2402_1_24 (ec23433_2402_1_622 I A C r ℓ) (ec23433_2402_1_489 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_676 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_132) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_132 (ec23433_2402_1_204 r ℓ) (ec23433_2402_1_664 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_677 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_149) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_149 (ec23433_2402_1_204 r ℓ) (ec23433_2402_1_663 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_678 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @ZMod.cast.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_609 I A C ℓ) (ec23433_2402_1_307 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_679 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_194) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_194 (ec23433_2402_1_463 I A C r ℓ) (ec23433_2402_1_607 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_680 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Semigroup.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ @Monoid.toSemigroup.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_659 I A C ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_681 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_326 I A C ℓ (ec23433_2402_1_323 I A C ℓ (ec23433_2402_1_609 I A C ℓ))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_687 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ (ec23433_2402_1_7 I A u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_688 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ ec23433_2402_1_70

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_692 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) (ℓ : Nat) ↦ ec23433_2402_1_681 I A C ℓ (ec23433_2402_1_121 I A C u)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_697 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_183) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_183 (ec23433_2402_1_286 I A C) (ec23433_2402_1_669 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_698 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_164) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_164 (ec23433_2402_1_134 I A C) (ec23433_2402_1_677 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_712 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_211) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_211 (ec23433_2402_1_283 I A C) (ec23433_2402_1_679 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_714 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec23433_2402_1_60) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec23433_2402_1_60 (ec23433_2402_1_437 I A C r ℓ) (ec23433_2402_1_675 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_719 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_163) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_163 (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_676 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_721 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → Int → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_326 I A C ℓ (ec23433_2402_1_323 I A C ℓ (@AddCommGroupWithOne.toAddGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@NonAssocRing.toAddCommGroupWithOne.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_608 I A C ℓ))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_722 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_335 I A C ℓ (ec23433_2402_1_330 I A C ℓ (ec23433_2402_1_328 I A C ℓ (@instMulZeroClassOfSemiring.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_610 I A C ℓ))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_723 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_223) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_223 (ec23433_2402_1_213 r ℓ) (ec23433_2402_1_712 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_725 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_189) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_189 (ec23433_2402_1_459 I A C r ℓ) (ec23433_2402_1_697 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_726 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_197) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_197 (ec23433_2402_1_460 I A C r ℓ) (ec23433_2402_1_698 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_729 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_193) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_193 (ec23433_2402_1_287 I A C) (ec23433_2402_1_719 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_730 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec23433_2402_1_109) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec23433_2402_1_109 (ec23433_2402_1_440 I A C r ℓ) (ec23433_2402_1_714 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_734 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23433_2402_1_127 (ec23433_2402_1_730 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_746 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_207) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_207 (ec23433_2402_1_134 I A C) (ec23433_2402_1_729 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_747 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_210) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_210 (ec23433_2402_1_286 I A C) (ec23433_2402_1_726 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_748 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_206) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_206 (ec23433_2402_1_287 I A C) (ec23433_2402_1_725 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_749 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_335 I A C ℓ (ec23433_2402_1_330 I A C ℓ (ec23433_2402_1_328 I A C ℓ (@MulZeroOneClass.toMulZeroClass.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@MonoidWithZero.toMulZeroOneClass.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_660 I A C ℓ)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_750 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 917572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 917572) ec23433_2402_1_233) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 917572) ec23433_2402_1_233 (ec23433_2402_1_343 I A C ℓ) (ec23433_2402_1_723 I A C n r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_752 :
    (I A : Type) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → (ℓ : Nat) → ZMod (ec23433_2402_1_307 I A C ℓ) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ℓ : Nat) ↦ ec23433_2402_1_335 I A C ℓ (ec23433_2402_1_330 I A C ℓ (@NegZeroClass.toZero.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@SubNegZeroMonoid.toNegZeroClass.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@SubtractionMonoid.toSubNegZeroMonoid.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (@AddGroup.toSubtractionMonoid.{0} (ZMod (ec23433_2402_1_307 I A C ℓ)) (ec23433_2402_1_658 I A C ℓ))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_753 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16528) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16528) ec23433_2402_1_219) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16528) ec23433_2402_1_219 ec23433_2402_1_247 (ec23433_2402_1_748 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_754 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) ec23433_2402_1_220) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) ec23433_2402_1_220 ec23433_2402_1_247 (ec23433_2402_1_747 I A C r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_755 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68304) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68304) ec23433_2402_1_225) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (r : Real) (ℓ : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68304) ec23433_2402_1_225 ec23433_2402_1_247 (ec23433_2402_1_746 I A C r ℓ)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The target label

Choose the auxiliary t tuple so that the linear combination of the
Jacobian powers divides them all.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

open MvPolynomial

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_201 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Nat), @Even.{0} Nat instAddNat n → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) n)) (@LT.lt.{0} Real Real.instLT (ec9403_3318_1_147 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) n)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec9403_3318_1_147 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_248 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_147 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_147 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_147 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_147 I A C) → @LE.le.{0} Real Real.instLE (ec9403_3318_1_147 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec9403_3318_1_147 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_453 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_147 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) ec9403_3318_1_86)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) ec9403_3318_1_86)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_3318_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_147 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_147 I A C) → @LE.le.{0} Real Real.instLE (ec9403_3318_1_147 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) ec9403_3318_1_86) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec9403_3318_1_248 I A C ec9403_3318_1_86 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_454 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_147 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) ec9403_3318_1_99)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) ec9403_3318_1_99)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_3318_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_147 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_147 I A C) → @LE.le.{0} Real Real.instLE (ec9403_3318_1_147 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) ec9403_3318_1_99) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec9403_3318_1_248 I A C ec9403_3318_1_99 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_460 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) ec9403_3318_1_99)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_3318_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_147 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec9403_3318_1_454 I A C).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_461 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec9403_3318_1_147 I A C) ec9403_3318_1_86)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec9403_3318_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_147 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec9403_3318_1_453 I A C).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_554 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_521 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_521 I A C) → @LT.lt.{0} Real Real.instLT H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec9403_3318_1_521 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec9403_3318_1_521 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_521 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_521 I A C) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec9403_3318_1_521 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec9403_3318_1_521 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_521 I A C) → @LE.le.{0} Real Real.instLE (ec9403_3318_1_521 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_521 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_521 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))))))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec9403_3318_1_521 I A C) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_560 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_520 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_520 I A C) → @LT.lt.{0} Real Real.instLT H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec9403_3318_1_520 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec9403_3318_1_520 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_520 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_520 I A C) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec9403_3318_1_520 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec9403_3318_1_520 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_520 I A C) → @LE.le.{0} Real Real.instLE (ec9403_3318_1_520 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_520 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_520 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))))))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec9403_3318_1_520 I A C) H

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_580 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_520 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_520 I A C) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec9403_3318_1_520 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec9403_3318_1_520 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_520 I A C) → @LE.le.{0} Real Real.instLE (ec9403_3318_1_520 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_520 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_520 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_520 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ (ec9403_3318_1_560 I A C H).2.2.2.2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_582 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_521 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_521 I A C) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec9403_3318_1_521 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec9403_3318_1_521 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec9403_3318_1_521 I A C) → @LE.le.{0} Real Real.instLE (ec9403_3318_1_521 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) H → @LE.le.{0} Real Real.instLE H (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_521 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec9403_3318_1_521 I A C) H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_521 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H))))))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ (ec9403_3318_1_554 I A C H).2.2.2.2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_657 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 ec9403_3318_1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 ec9403_3318_1_584 d t :=
  ec9403_3318_1_256 ec9403_3318_1_584

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_659 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 ec9403_3318_1_584 ec9403_3318_1_133 ec9403_3318_1_584 :=
  ec9403_3318_1_204 ec9403_3318_1_584

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 ec9403_3318_1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 ec9403_3318_1_584) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_133 d) :=
  ec9403_3318_1_238 ec9403_3318_1_584

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_661 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 ec9403_3318_1_584 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 ec9403_3318_1_584) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_133 d) :=
  ec9403_3318_1_240 ec9403_3318_1_584

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_663 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_658 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec9403_3318_1_658

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_665 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_658 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_658 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_658 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_3318_1_658

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_683 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_686 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_687 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_103 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_689 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630 ec9403_3318_1_103 ec9403_3318_1_630 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_690 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_112 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec9403_3318_1_112 ec9403_3318_1_632

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_702 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_222 (ec9403_3318_1_642 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_703 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_135 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_212 (ec9403_3318_1_642 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_704 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_135 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_229 (ec9403_3318_1_642 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_707 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_253 (ec9403_3318_1_642 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_709 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_706 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_706 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_706 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_711 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_706 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_706 I A C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_706 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_706 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_712 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_706 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_706 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_706 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_760 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_762 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705 ec9403_3318_1_227 ec9403_3318_1_705 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_765 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_767 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_768 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_722 n) ec9403_3318_1_135 (ec9403_3318_1_722 n) :=
  fun (n : Real) ↦ ec9403_3318_1_222 (ec9403_3318_1_722 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_769 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_722 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_722 n) d t :=
  fun (n : Real) ↦ ec9403_3318_1_253 (ec9403_3318_1_722 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_770 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_761 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_761 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_3318_1_761

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_771 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_722 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_722 n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_135 d) :=
  fun (n : Real) ↦ ec9403_3318_1_229 (ec9403_3318_1_722 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_772 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_761 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_761 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec9403_3318_1_761

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_774 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_761 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_761 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_761 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec9403_3318_1_761

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_775 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_761 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_761 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec9403_3318_1_761

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_776 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_761 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_761 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_761 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec9403_3318_1_761

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_777 :
    ∀ (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_722 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_722 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_135 d) :=
  fun (n : Real) ↦ ec9403_3318_1_212 (ec9403_3318_1_722 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_778 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 ec9403_3318_1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 ec9403_3318_1_728) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_135 d) :=
  ec9403_3318_1_229 ec9403_3318_1_728

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_779 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_773 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_773 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_773 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_780 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_781 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_782 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 ec9403_3318_1_728 ec9403_3318_1_135 ec9403_3318_1_728 :=
  ec9403_3318_1_222 ec9403_3318_1_728

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_784 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 ec9403_3318_1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec9403_3318_1_135 ec9403_3318_1_728) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_135 d) :=
  ec9403_3318_1_212 ec9403_3318_1_728

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_786 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725 ec9403_3318_1_142 ec9403_3318_1_725 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_787 :
    ∀ (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_773 n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_773 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_773 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_788 :
    ∀ (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_773 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_773 n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_773 n) (Nat.add k l) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_773 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_789 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 ec9403_3318_1_728 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 ec9403_3318_1_728 d t :=
  ec9403_3318_1_253 ec9403_3318_1_728

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_790 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_142 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_793 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_783 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec9403_3318_1_783 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec9403_3318_1_783

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_794 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_785 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_785 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_3318_1_785

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_796 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec9403_3318_1_783

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_797 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_783 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec9403_3318_1_783

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_798 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_785 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec9403_3318_1_785 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec9403_3318_1_785

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_815 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec9403_3318_1_605 I A C H) (ec9403_3318_1_605 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_605 I A C H) (ec9403_3318_1_605 I A C H)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec9403_3318_1_605 I A C H) (ec9403_3318_1_605 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_816 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27056) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_167 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_817 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27056) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_167 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_820 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C) ec9403_3318_1_162 (ec9403_3318_1_799 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_822 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_162 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_823 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_824 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27056) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_826 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_162 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_827 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C) ec9403_3318_1_167 (ec9403_3318_1_795 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_829 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_825 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_825 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_825 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_830 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_819 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_819 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_819 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_831 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_825 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_825 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_825 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_832 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_825 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_825 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_825 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_833 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_819 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_819 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_819 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_834 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_819 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_819 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_819 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_852 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_835 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_835 I A C H)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_835 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_884 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_125) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_898 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_901 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_158 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_902 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573833472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573833472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573833472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_158 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_903 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_904 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_900 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_900 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_900 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_905 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_900 I A C H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_900 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_900 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_907 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_900 I A C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_900 I A C H) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_900 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_921 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 ec9403_3318_1_584 ec9403_3318_1_87 ec9403_3318_1_458 :=
  ec9403_3318_1_657 ec9403_3318_1_87 ec9403_3318_1_68 ec9403_3318_1_458 ec9403_3318_1_659

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_925 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_125) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_928 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_929 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_259 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_930 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_218 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_931 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_932 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5484) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_933 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5484) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5484) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5484) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_259 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_934 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_935 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_214 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_937 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9268) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_218 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_939 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_214 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_941 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9268) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9268) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9268) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_942 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_943 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_938 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_938 I A C H) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_938 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_944 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_936 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_936 I A C H) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_936 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_945 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_940 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_940 I A C H) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_940 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_946 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_940 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_947 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_936 I A C H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_936 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_936 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_948 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_938 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_949 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_940 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_940 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_940 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_950 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_938 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_938 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_938 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_951 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_940 I A C H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_940 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_952 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_938 I A C H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_938 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_953 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_940 I A C H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_940 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_940 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_954 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_938 I A C H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_938 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_938 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_955 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_936 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_956 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_936 I A C H) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_936 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_968 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_900 I A C H) ec9403_3318_1_125 ec9403_3318_1_262 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_900 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec9403_3318_1_125) (Nat.mul n ec9403_3318_1_262) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_905 I A C H ec9403_3318_1_125 ec9403_3318_1_262

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_972 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630 ec9403_3318_1_6 ec9403_3318_1_223 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec9403_3318_1_103 ec9403_3318_1_630 ec9403_3318_1_6 ec9403_3318_1_493 ec9403_3318_1_223 ec9403_3318_1_689

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_977 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_978 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_87 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_980 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_981 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_84 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_982 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_84 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_983 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_87 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_984 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_976 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_976 I A ec_h2 C H) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_976 I A ec_h2 C H) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_976 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_985 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n) ec9403_3318_1_100 (ec9403_3318_1_528 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_707 I A C n ec9403_3318_1_100 (ec9403_3318_1_63 n) (ec9403_3318_1_528 I A C) (ec9403_3318_1_702 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_992 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_979 I A C H) ec9403_3318_1_312 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_979 I A C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_979 I A C H) (Nat.add ec9403_3318_1_312 l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_979 I A C H) ec9403_3318_1_312

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_994 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_239 (ec9403_3318_1_986 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_995 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_252 (ec9403_3318_1_986 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_997 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_156 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_236 (ec9403_3318_1_986 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_998 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_156 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_234 (ec9403_3318_1_986 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1006 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705 ec9403_3318_1_134 ec9403_3318_1_596 :=
  ec9403_3318_1_760 ec9403_3318_1_134 ec9403_3318_1_68 ec9403_3318_1_596 ec9403_3318_1_762

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1010 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_722 n) ec9403_3318_1_100 ec9403_3318_1_651 :=
  fun (n : Real) ↦ ec9403_3318_1_769 n ec9403_3318_1_100 (ec9403_3318_1_63 n) ec9403_3318_1_651 (ec9403_3318_1_768 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1011 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 ec9403_3318_1_584 ec9403_3318_1_23 ec9403_3318_1_225 :=
  ec9403_3318_1_657 ec9403_3318_1_23 ec9403_3318_1_73 ec9403_3318_1_225 ec9403_3318_1_921

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1013 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725 ec9403_3318_1_102 ec9403_3318_1_480 :=
  ec9403_3318_1_780 ec9403_3318_1_102 ec9403_3318_1_493 ec9403_3318_1_480 ec9403_3318_1_786

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1015 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 ec9403_3318_1_728 ec9403_3318_1_100 ec9403_3318_1_651 :=
  ec9403_3318_1_789 ec9403_3318_1_100 ec9403_3318_1_73 ec9403_3318_1_651 ec9403_3318_1_782

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1016 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) ec9403_3318_1_540 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_996 I A C H) (Nat.add ec9403_3318_1_540 l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_996 I A C H) ec9403_3318_1_540

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1029 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_133 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_238 (ec9403_3318_1_1028 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1030 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H) d t :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_256 (ec9403_3318_1_1028 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1031 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_204 (ec9403_3318_1_1028 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1032 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_133 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_240 (ec9403_3318_1_1028 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1034 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1033 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_1033 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1035 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_642 I A C n) ec9403_3318_1_16 (ec9403_3318_1_406 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec9403_3318_1_707 I A C n ec9403_3318_1_16 ec9403_3318_1_125 (ec9403_3318_1_406 I A C) (ec9403_3318_1_985 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1036 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1033 I A ec_h2 C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1033 I A ec_h2 C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1033 I A ec_h2 C H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_1033 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1038 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1033 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1033 I A ec_h2 C H) y l → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1033 I A ec_h2 C H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_1033 I A ec_h2 C H) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1039 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C) ec9403_3318_1_92 (ec9403_3318_1_529 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_823 I A C ec9403_3318_1_92 (ec9403_3318_1_541 I A C) (ec9403_3318_1_529 I A C) (ec9403_3318_1_820 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1040 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C) ec9403_3318_1_89 (ec9403_3318_1_525 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_824 I A C ec9403_3318_1_89 (ec9403_3318_1_542 I A C) (ec9403_3318_1_525 I A C) (ec9403_3318_1_827 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1047 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_263 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1050 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_263 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1051 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) d t :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1053 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1054 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1048 I A ec_h2 C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1048 I A ec_h2 C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1048 I A ec_h2 C H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_1048 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1057 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H) d t :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_239 (ec9403_3318_1_1052 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1058 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_133 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_240 (ec9403_3318_1_1049 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1059 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H) d t :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_256 (ec9403_3318_1_1049 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1062 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_156 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_236 (ec9403_3318_1_1052 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1063 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_133 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_238 (ec9403_3318_1_1049 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1064 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_252 (ec9403_3318_1_1052 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1065 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_204 (ec9403_3318_1_1049 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1066 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9019404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9019404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9019404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_156 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_234 (ec9403_3318_1_1052 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1067 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1061 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_1061 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1068 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1061 I A ec_h2 C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1061 I A ec_h2 C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1061 I A ec_h2 C H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_1061 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1073 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec9403_3318_1_142 ec9403_3318_1_725 ec9403_3318_1_41 ec9403_3318_1_217 :=
  ec9403_3318_1_780 ec9403_3318_1_41 ec9403_3318_1_125 ec9403_3318_1_217 ec9403_3318_1_1013

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1075 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705 ec9403_3318_1_111 ec9403_3318_1_479 :=
  ec9403_3318_1_760 ec9403_3318_1_111 ec9403_3318_1_73 ec9403_3318_1_479 ec9403_3318_1_1006

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1077 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1078 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_132 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1079 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_132 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1080 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H) d t :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1082 :
    ∀ (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 (ec9403_3318_1_722 n) ec9403_3318_1_16 ec9403_3318_1_331 :=
  fun (n : Real) ↦ ec9403_3318_1_769 n ec9403_3318_1_16 ec9403_3318_1_488 ec9403_3318_1_331 (ec9403_3318_1_1010 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1084 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec9403_3318_1_135 ec9403_3318_1_728 ec9403_3318_1_16 ec9403_3318_1_331 :=
  ec9403_3318_1_789 ec9403_3318_1_16 ec9403_3318_1_488 ec9403_3318_1_331 ec9403_3318_1_1015

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1092 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22632) ec9403_3318_1_162 (ec9403_3318_1_799 I A C) ec9403_3318_1_11 ec9403_3318_1_297 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_823 I A C ec9403_3318_1_11 (ec9403_3318_1_235 I A C) ec9403_3318_1_297 (ec9403_3318_1_1039 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1093 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27056) ec9403_3318_1_167 (ec9403_3318_1_795 I A C) ec9403_3318_1_15 ec9403_3318_1_336 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec9403_3318_1_824 I A C ec9403_3318_1_15 (ec9403_3318_1_235 I A C) ec9403_3318_1_336 (ec9403_3318_1_1040 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1095 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H) ec9403_3318_1_108 (ec9403_3318_1_726 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_898 I A C H ec9403_3318_1_108 (ec9403_3318_1_624 I A C H) (ec9403_3318_1_726 I A C H) (ec9403_3318_1_903 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1097 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) ec9403_3318_1_141 ec9403_3318_1_751 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_942 I A C H ec9403_3318_1_141 (ec9403_3318_1_626 I A C H) ec9403_3318_1_751 (ec9403_3318_1_934 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1098 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) ec9403_3318_1_163 (ec9403_3318_1_865 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_932 I A C H ec9403_3318_1_163 (ec9403_3318_1_7 H) (ec9403_3318_1_865 I A C H) (ec9403_3318_1_928 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1099 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) ec9403_3318_1_153 (ec9403_3318_1_862 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_941 I A C H ec9403_3318_1_153 (ec9403_3318_1_7 H) (ec9403_3318_1_862 I A C H) (ec9403_3318_1_931 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_3318_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_227 ec9403_3318_1_36) :=
  ec9403_3318_1_767 ec9403_3318_1_36 ec9403_3318_1_125 ec9403_3318_1_228 ec9403_3318_1_1075

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1102 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec9403_3318_1_227 ec9403_3318_1_705 ec9403_3318_1_36 ec9403_3318_1_228 :=
  ec9403_3318_1_760 ec9403_3318_1_36 ec9403_3318_1_125 ec9403_3318_1_228 ec9403_3318_1_1075

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1105 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H) ec9403_3318_1_9 ec9403_3318_1_334 :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H) ec9403_3318_1_9 (ec9403_3318_1_895 I A ec_h2 C H) ec9403_3318_1_334 (ec9403_3318_1_980 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1106 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H) ec9403_3318_1_23 (ec9403_3318_1_844 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H) ec9403_3318_1_23 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_844 I A C H) (ec9403_3318_1_977 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1107 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec9403_3318_1_87 (ec9403_3318_1_966 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_3318_1_605 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_87 ec9403_3318_1_23) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_978 I A C H ec9403_3318_1_23 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_844 I A C H) (ec9403_3318_1_977 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1110 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_3318_1_605 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_156 ec9403_3318_1_81) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_997 I A C H ec9403_3318_1_81 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_873 I A C H) (ec9403_3318_1_995 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1111 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H) ec9403_3318_1_81 (ec9403_3318_1_873 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_994 I A C H ec9403_3318_1_81 (ec9403_3318_1_605 I A C H) (ec9403_3318_1_873 I A C H) (ec9403_3318_1_995 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1114 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_547 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1115 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_547 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1117 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1118 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1120 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_1116 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1121 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_1116 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1122 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_1116 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1123 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_1116 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1124 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_3318_1_1116 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1125 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1116 I A C n H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec9403_3318_1_1116 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1126 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_1116 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1127 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1116 I A C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_1116 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1129 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H) ec9403_3318_1_46 ec9403_3318_1_341 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_898 I A C H ec9403_3318_1_46 (ec9403_3318_1_605 I A C H) ec9403_3318_1_341 (ec9403_3318_1_1095 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1132 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) ec9403_3318_1_104 ec9403_3318_1_522 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_942 I A C H ec9403_3318_1_104 ec9403_3318_1_493 ec9403_3318_1_522 (ec9403_3318_1_1097 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1134 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019400) ec9403_3318_1_84 (ec9403_3318_1_965 I A ec_h2 C H)) ec9403_3318_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_84 (nat_lit 1)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_981 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019400)) (ec9403_3318_1_1105 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1135 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) ec9403_3318_1_106 (ec9403_3318_1_738 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_932 I A C H ec9403_3318_1_106 (ec9403_3318_1_542 I A C) (ec9403_3318_1_738 I A C H) (ec9403_3318_1_1098 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1136 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) ec9403_3318_1_91 (ec9403_3318_1_739 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_941 I A C H ec9403_3318_1_91 (ec9403_3318_1_541 I A C) (ec9403_3318_1_739 I A C H) (ec9403_3318_1_1099 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1139 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573833472) ec9403_3318_1_158 (ec9403_3318_1_879 I A C H)) ec9403_3318_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_158 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_902 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573833472)) (ec9403_3318_1_1129 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1145 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec9403_3318_1_1140 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1146 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_3318_1_1140 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1147 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_1140 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1149 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_1140 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1150 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_1140 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1151 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H) ec9403_3318_1_87 (ec9403_3318_1_1019 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1030 I A ec_h2 C H ec9403_3318_1_87 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1019 I A ec_h2 C H) (ec9403_3318_1_1031 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1154 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H) ec9403_3318_1_60 ec9403_3318_1_325 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_942 I A C H ec9403_3318_1_60 ec9403_3318_1_200 ec9403_3318_1_325 (ec9403_3318_1_1132 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1155 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) ec9403_3318_1_156 (ec9403_3318_1_1026 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1051 I A ec_h2 C H ec9403_3318_1_156 (ec9403_3318_1_121 A ec_h2) (ec9403_3318_1_1026 I A ec_h2 C H) (ec9403_3318_1_1053 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1156 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_986 I A C H) ec9403_3318_1_8 ec9403_3318_1_347 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_994 I A C H ec9403_3318_1_8 (ec9403_3318_1_835 I A C H) ec9403_3318_1_347 (ec9403_3318_1_1111 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1159 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H) ec9403_3318_1_87 (ec9403_3318_1_911 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1059 I A ec_h2 C H ec9403_3318_1_87 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_911 I A ec_h2 C H) (ec9403_3318_1_1065 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1160 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H) ec9403_3318_1_81 (ec9403_3318_1_914 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1057 I A ec_h2 C H ec9403_3318_1_81 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_914 I A ec_h2 C H) (ec9403_3318_1_1064 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1161 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9268) ec9403_3318_1_218 (ec9403_3318_1_890 I A C H) ec9403_3318_1_47 ec9403_3318_1_319 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_941 I A C H ec9403_3318_1_47 (ec9403_3318_1_624 I A C H) ec9403_3318_1_319 (ec9403_3318_1_1136 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1162 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5484) ec9403_3318_1_259 (ec9403_3318_1_892 I A C H) ec9403_3318_1_33 ec9403_3318_1_304 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_932 I A C H ec9403_3318_1_33 (ec9403_3318_1_626 I A C H) ec9403_3318_1_304 (ec9403_3318_1_1135 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1163 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_601 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1164 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) d t :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1165 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 148528) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 148528) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 148528) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_601 d) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1167 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1168 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1169 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1170 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1171 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1172 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1173 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1174 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1175 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1176 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1166 I A ec_h2 C n H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1177 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec9403_3318_1_1166 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1179 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10348) ec9403_3318_1_214 (ec9403_3318_1_891 I A C H)) ec9403_3318_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_214 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_935 I A C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10348)) (ec9403_3318_1_1154 I A C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1180 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H) ec9403_3318_1_97 (ec9403_3318_1_987 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1080 I A ec_h2 C H ec9403_3318_1_97 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_987 I A ec_h2 C H) (ec9403_3318_1_1077 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1181 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H)) (ec9403_3318_1_895 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_132 ec9403_3318_1_97) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1078 I A ec_h2 C H ec9403_3318_1_97 (ec9403_3318_1_895 I A ec_h2 C H) (ec9403_3318_1_987 I A ec_h2 C H) (ec9403_3318_1_1077 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1186 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1028 I A ec_h2 C H) ec9403_3318_1_23 (ec9403_3318_1_878 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1030 I A ec_h2 C H ec9403_3318_1_23 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_878 I A ec_h2 C H) (ec9403_3318_1_1151 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1188 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H) ec9403_3318_1_8 ec9403_3318_1_347 :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1057 I A ec_h2 C H ec9403_3318_1_8 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_347 (ec9403_3318_1_1160 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1189 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec9403_3318_1_133 (ec9403_3318_1_1049 I A ec_h2 C H) ec9403_3318_1_23 ec9403_3318_1_333 :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1059 I A ec_h2 C H ec9403_3318_1_23 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_333 (ec9403_3318_1_1159 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1190 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) ec9403_3318_1_81 (ec9403_3318_1_914 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1051 I A ec_h2 C H ec9403_3318_1_81 (ec9403_3318_1_835 I A C H) (ec9403_3318_1_914 I A ec_h2 C H) (ec9403_3318_1_1155 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1191 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec9403_3318_1_132 (ec9403_3318_1_1071 I A ec_h2 C H) ec9403_3318_1_35 ec9403_3318_1_320 :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1080 I A ec_h2 C H ec9403_3318_1_35 (ec9403_3318_1_961 I A ec_h2 C H) ec9403_3318_1_320 (ec9403_3318_1_1180 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1195 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9019404) ec9403_3318_1_156 (ec9403_3318_1_1052 I A ec_h2 C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_3318_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_156 (nat_lit 1)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1062 I A ec_h2 C H (nat_lit 1) ec9403_3318_1_125 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9019404)) (ec9403_3318_1_1188 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1198 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_527 (ec9403_3318_1_1108 I A C n H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_527 ec9403_3318_1_68 (ec9403_3318_1_1108 I A C n H) (ec9403_3318_1_1117 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1202 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9019404) ec9403_3318_1_263 (ec9403_3318_1_1043 I A ec_h2 C H) ec9403_3318_1_8 ec9403_3318_1_347 :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1051 I A ec_h2 C H ec9403_3318_1_8 (ec9403_3318_1_866 I A ec_h2 C H) ec9403_3318_1_347 (ec9403_3318_1_1190 I A ec_h2 C H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1205 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_573 (ec9403_3318_1_1153 I A ec_h2 C n H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_573 ec9403_3318_1_68 (ec9403_3318_1_1153 I A ec_h2 C n H) (ec9403_3318_1_1167 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1206 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_515 (ec9403_3318_1_1104 I A C n H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_515 ec9403_3318_1_73 (ec9403_3318_1_1104 I A C n H) (ec9403_3318_1_1198 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1208 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_496 (ec9403_3318_1_1100 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_496 (ec9403_3318_1_63 n) (ec9403_3318_1_1100 I A C H) (ec9403_3318_1_1206 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1209 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_558 (ec9403_3318_1_1152 I A ec_h2 C n H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_558 ec9403_3318_1_73 (ec9403_3318_1_1152 I A ec_h2 C n H) (ec9403_3318_1_1205 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1212 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_475 (ec9403_3318_1_1087 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_475 ec9403_3318_1_488 (ec9403_3318_1_1087 I A C H) (ec9403_3318_1_1208 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1214 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_438 (ec9403_3318_1_1070 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_438 (ec9403_3318_1_541 I A C) (ec9403_3318_1_1070 I A C H) (ec9403_3318_1_1212 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1215 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_524 (ec9403_3318_1_1128 I A ec_h2 C n H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_524 (ec9403_3318_1_908 I A ec_h2 C H) (ec9403_3318_1_1128 I A ec_h2 C n H) (ec9403_3318_1_1209 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1216 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_411 (ec9403_3318_1_1022 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_411 (ec9403_3318_1_624 I A C H) (ec9403_3318_1_1022 I A C H) (ec9403_3318_1_1214 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1219 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)) (ec9403_3318_1_235 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_547 ec9403_3318_1_378) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1114 I A C n H ec9403_3318_1_378 (ec9403_3318_1_235 I A C) (ec9403_3318_1_1001 I A C H) (ec9403_3318_1_1216 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1220 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_378 (ec9403_3318_1_1001 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_378 (ec9403_3318_1_235 I A C) (ec9403_3318_1_1001 I A C H) (ec9403_3318_1_1216 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1221 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_511 (ec9403_3318_1_1096 I A ec_h2 C n H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_511 (ec9403_3318_1_964 I A ec_h2 C H) (ec9403_3318_1_1096 I A ec_h2 C n H) (ec9403_3318_1_1215 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1223 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_323 (ec9403_3318_1_988 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_323 (ec9403_3318_1_7 H) (ec9403_3318_1_988 I A C H) (ec9403_3318_1_1220 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1225 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_484 (ec9403_3318_1_1086 I A C n H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_484 (ec9403_3318_1_184 A ec_h2) (ec9403_3318_1_1086 I A C n H) (ec9403_3318_1_1221 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1226 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_260 (ec9403_3318_1_886 I A C H) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_260 (ec9403_3318_1_542 I A C) (ec9403_3318_1_886 I A C H) (ec9403_3318_1_1223 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1228 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_150 ec9403_3318_1_727 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_150 (ec9403_3318_1_626 I A C H) ec9403_3318_1_727 (ec9403_3318_1_1226 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1229 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_470 (ec9403_3318_1_1072 I A C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_470 (ec9403_3318_1_63 n) (ec9403_3318_1_1072 I A C H) (ec9403_3318_1_1225 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1230 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (ec9403_3318_1_63 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_601 ec9403_3318_1_470) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_470 (ec9403_3318_1_63 n) (ec9403_3318_1_1072 I A C H) (ec9403_3318_1_1225 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1231 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_94 ec9403_3318_1_483 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_94 ec9403_3318_1_493 ec9403_3318_1_483 (ec9403_3318_1_1228 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1232 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_3318_1_493) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_547 ec9403_3318_1_94) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1115 I A C n H ec9403_3318_1_94 ec9403_3318_1_493 ec9403_3318_1_483 (ec9403_3318_1_1228 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1233 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H)) ec9403_3318_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_547 ec9403_3318_1_94) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1114 I A C n H ec9403_3318_1_94 ec9403_3318_1_493 ec9403_3318_1_483 (ec9403_3318_1_1228 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1234 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19088) ec9403_3318_1_547 (ec9403_3318_1_1109 I A C n H) ec9403_3318_1_21 ec9403_3318_1_226 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1118 I A C n H ec9403_3318_1_21 ec9403_3318_1_125 ec9403_3318_1_226 (ec9403_3318_1_1231 I A C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1235 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_435 (ec9403_3318_1_1042 I A C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_435 ec9403_3318_1_488 (ec9403_3318_1_1042 I A C H) (ec9403_3318_1_1229 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1236 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_429 (ec9403_3318_1_1020 I A C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_429 (ec9403_3318_1_235 I A C) (ec9403_3318_1_1020 I A C H) (ec9403_3318_1_1235 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1237 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_377 (ec9403_3318_1_1003 I A C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_377 (ec9403_3318_1_7 H) (ec9403_3318_1_1003 I A C H) (ec9403_3318_1_1236 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1251 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_301 (ec9403_3318_1_962 I A C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_301 (ec9403_3318_1_542 I A C) (ec9403_3318_1_962 I A C H) (ec9403_3318_1_1237 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1252 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_3318_1_542 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_601 ec9403_3318_1_301) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_301 (ec9403_3318_1_542 I A C) (ec9403_3318_1_962 I A C H) (ec9403_3318_1_1237 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1253 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (ec9403_3318_1_542 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_601 ec9403_3318_1_301) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_301 (ec9403_3318_1_542 I A C) (ec9403_3318_1_962 I A C H) (ec9403_3318_1_1237 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1261 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (ec9403_3318_1_626 I A C H) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_601 ec9403_3318_1_254) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_254 (ec9403_3318_1_626 I A C H) ec9403_3318_1_814 (ec9403_3318_1_1251 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1262 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec9403_3318_1_626 I A C H)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_601 ec9403_3318_1_254) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_254 (ec9403_3318_1_626 I A C H) ec9403_3318_1_814 (ec9403_3318_1_1251 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1263 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_254 ec9403_3318_1_814 :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_254 (ec9403_3318_1_626 I A C H) ec9403_3318_1_814 (ec9403_3318_1_1251 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1270 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) ec9403_3318_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_601 ec9403_3318_1_159) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_159 ec9403_3318_1_493 ec9403_3318_1_635 (ec9403_3318_1_1263 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1271 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_3318_1_493) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_601 ec9403_3318_1_159) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_159 ec9403_3318_1_493 ec9403_3318_1_635 (ec9403_3318_1_1263 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1272 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_159 ec9403_3318_1_635 :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_159 ec9403_3318_1_493 ec9403_3318_1_635 (ec9403_3318_1_1263 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1281 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_109 ec9403_3318_1_481 :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_109 ec9403_3318_1_200 ec9403_3318_1_481 (ec9403_3318_1_1272 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1282 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) ec9403_3318_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_601 ec9403_3318_1_109) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_109 ec9403_3318_1_200 ec9403_3318_1_481 (ec9403_3318_1_1272 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1283 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_3318_1_200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_601 ec9403_3318_1_109) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_109 ec9403_3318_1_200 ec9403_3318_1_481 (ec9403_3318_1_1272 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1316 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_3318_1_125) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_601 ec9403_3318_1_5) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1163 I A ec_h2 C n H ec9403_3318_1_5 ec9403_3318_1_125 ec9403_3318_1_243 (ec9403_3318_1_1281 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1317 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H) ec9403_3318_1_5 ec9403_3318_1_243 :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1164 I A ec_h2 C n H ec9403_3318_1_5 ec9403_3318_1_125 ec9403_3318_1_243 (ec9403_3318_1_1281 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1318 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) ec9403_3318_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_601 ec9403_3318_1_5) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1165 I A ec_h2 C n H ec9403_3318_1_5 ec9403_3318_1_125 ec9403_3318_1_243 (ec9403_3318_1_1281 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1328 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) ec9403_3318_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_3318_1_601 (nat_lit 1)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1165 I A ec_h2 C n H (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 148528)) (ec9403_3318_1_1317 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1329 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 148528) ec9403_3318_1_601 (ec9403_3318_1_1158 I A ec_h2 C n H)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec9403_3318_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_3318_1_601 (nat_lit 1)) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1163 I A ec_h2 C n H (nat_lit 1) ec9403_3318_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 148528)) (ec9403_3318_1_1317 I A ec_h2 C n H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1507 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec9403_3318_1_1140 I A ec_h2 C H) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1149 I A ec_h2 C H

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1509 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1147 I A ec_h2 C H

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1510 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1140 I A ec_h2 C H) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) ↦ ec9403_3318_1_1150 I A ec_h2 C H

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1512 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1177 I A ec_h2 C n H

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1513 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec9403_3318_1_1166 I A ec_h2 C n H) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) ↦ ec9403_3318_1_1171 I A ec_h2 C n H

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1515 :
    ∀ (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real), Not (@LE.le.{0} Real Real.instLE (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_602 I A C H)) → @LT.lt.{0} Real Real.instLT (ec9403_3318_1_1505 I A C H) (ec9403_3318_1_1506 I A ec_h2 C H) :=
  fun (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (H : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec9403_3318_1_961 I A ec_h2 C H) (ec9403_3318_1_602 I A C H))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec9403_3318_1_1506 I A ec_h2 C H) (ec9403_3318_1_1505 I A C H) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1524 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → A → I → Int :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1519 I A (ec9403_3318_1_1521 I A x y t)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1525 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → Int :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_64 I A (ec9403_3318_1_1521 I A x y t)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1529 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → Int :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1525 I A x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1530 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → A → I → Int :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1524 I A x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1534 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → Int :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1529 I A x y t

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1535 :
    (I A : Type) → (I → Int) → (A → I → Int) → (A → Int) → A → I → Int :=
  fun (I A : Type) (x : I → Int) (y : A → I → Int) (t : A → Int) ↦ ec9403_3318_1_1530 I A x y t

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end


