-- Prove2me | Definitions.hex_e5.hex_68.Def_OAIQ844VE257
-- name    : OAIQ844VE257
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:09:26.541412+00:00
-- url     : https://prove2.me/theorems/e568a60c-c42e-5a91-96fd-19b2180b14f9
-- title:
--   Definitions bundle OAIQ844VE257 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 706 declarations of OpenAI's Lean: 325 definitions and 381 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_213`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_224`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_227`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_230`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_232`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_234`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_235`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec4053_1551_1_241` and 285 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ProbeDimensions`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE213` and `OAIQ844VE240` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE270` and `OAIQ844VE283`.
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
import Definitions.hex_39.hex_59.Def_OAIQ844VE213
import Definitions.hex_07.hex_f7.Def_OAIQ844VE240

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeDimensions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

theorem ec4053_686_1_27 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

@[reducible] noncomputable def ec4053_686_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_94

@[reducible] noncomputable def ec4053_686_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_105

@[reducible] noncomputable def ec4053_686_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_105

@[reducible] noncomputable def ec4053_686_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_106

@[reducible] noncomputable def ec4053_686_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_94

@[reducible] noncomputable def ec4053_686_1_131 :
    Nat :=
  ec4053_686_1_125 (nat_lit 1)

theorem ec4053_686_1_133 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec4053_686_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 9012) ec4053_686_1_106

@[reducible] noncomputable def ec4053_686_1_136 :
    Nat :=
  ec4053_686_1_127 (nat_lit 1)

theorem ec4053_686_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec4053_686_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 9012) ec4053_686_1_106

theorem ec4053_686_1_142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec4053_686_1_106) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 9012) ec4053_686_1_106

theorem ec4053_686_1_143 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec4053_686_1_106) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec4053_686_1_106 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9012) ec4053_686_1_106

@[reducible] noncomputable def ec4053_686_1_150 :
    Nat :=
  ec4053_686_1_115 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_151 :
    Nat :=
  ec4053_686_1_130 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_156 :
    Nat :=
  ec4053_686_1_111 (nat_lit 1)

theorem ec4053_686_1_159 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec4053_686_1_106), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 s ec4053_686_1_106 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 9012) ec4053_686_1_106

@[reducible] noncomputable def ec4053_686_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_138

@[reducible] noncomputable def ec4053_686_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_138

@[reducible] noncomputable def ec4053_686_1_182 :
    Nat :=
  ec4053_686_1_111 ec4053_686_1_2

@[reducible] noncomputable def ec4053_686_1_189 :
    Nat :=
  ec4053_686_1_130 ec4053_686_1_2

@[reducible] noncomputable def ec4053_686_1_195 :
    Nat :=
  ec4053_686_1_125 ec4053_686_1_13

@[reducible] noncomputable def ec4053_686_1_196 :
    Nat :=
  ec4053_686_1_166 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_200 :
    Nat :=
  ec4053_686_1_127 ec4053_686_1_11

@[reducible] noncomputable def ec4053_686_1_204 :
    Nat :=
  ec4053_686_1_115 ec4053_686_1_13

@[reducible] noncomputable def ec4053_686_1_206 :
    Nat :=
  ec4053_686_1_163 (nat_lit 1)

@[reducible] noncomputable def ec4053_686_1_209 :
    Nat :=
  Nat.mul (nat_lit 2125) ec4053_686_1_136

@[reducible] noncomputable def ec4053_686_1_211 :
    Nat :=
  Nat.mul (nat_lit 297) ec4053_686_1_151

@[reducible] noncomputable def ec4053_686_1_213 :
    Nat → Nat :=
  Nat.add ec4053_686_1_209

@[reducible] noncomputable def ec4053_686_1_223 :
    Nat :=
  ec4053_686_1_163 ec4053_686_1_23

@[reducible] noncomputable def ec4053_686_1_226 :
    Nat :=
  Nat.mul (nat_lit 64) ec4053_686_1_200

@[reducible] noncomputable def ec4053_686_1_227 :
    Nat :=
  ec4053_686_1_130 ec4053_686_1_58

@[reducible] noncomputable def ec4053_686_1_231 :
    Nat :=
  ec4053_686_1_125 ec4053_686_1_65

@[reducible] noncomputable def ec4053_686_1_234 :
    Nat :=
  ec4053_686_1_115 ec4053_686_1_65

@[reducible] noncomputable def ec4053_686_1_239 :
    Nat :=
  ec4053_686_1_127 ec4053_686_1_42

@[reducible] noncomputable def ec4053_686_1_241 :
    Nat :=
  ec4053_686_1_111 ec4053_686_1_58

@[reducible] noncomputable def ec4053_686_1_242 :
    Nat :=
  Nat.mul (nat_lit 594) ec4053_686_1_204

@[reducible] noncomputable def ec4053_686_1_243 :
    Nat :=
  Nat.mul (nat_lit 1485) ec4053_686_1_196

@[reducible] noncomputable def ec4053_686_1_246 :
    Nat :=
  ec4053_686_1_166 ec4053_686_1_23

@[reducible] noncomputable def ec4053_686_1_255 :
    Nat :=
  ec4053_686_1_166 ec4053_686_1_57

@[reducible] noncomputable def ec4053_686_1_257 :
    Nat :=
  Nat.mul (nat_lit 256) ec4053_686_1_231

@[reducible] noncomputable def ec4053_686_1_259 :
    Nat :=
  ec4053_686_1_163 ec4053_686_1_57

@[reducible] noncomputable def ec4053_686_1_260 :
    Nat :=
  Nat.mul (nat_lit 128) ec4053_686_1_241

@[reducible] noncomputable def ec4053_686_1_263 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_686_1_227

@[reducible] noncomputable def ec4053_686_1_271 :
    Nat :=
  ec4053_686_1_166 ec4053_686_1_101

@[reducible] noncomputable def ec4053_686_1_273 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_686_1_255

@[reducible] noncomputable def ec4053_686_1_274 :
    Nat :=
  ec4053_686_1_163 ec4053_686_1_101

@[reducible] noncomputable def ec4053_686_1_284 :
    Nat :=
  Nat.mul (nat_lit 64) ec4053_686_1_274

@[reducible] noncomputable def ec4053_686_1_296 :
    Nat :=
  Nat.add ec4053_686_1_150 ec4053_686_1_195

@[reducible] noncomputable def ec4053_686_1_315 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec4053_686_1_296

@[reducible] noncomputable def ec4053_686_1_326 :
    Nat :=
  Nat.add ec4053_686_1_211 ec4053_686_1_260

@[reducible] noncomputable def ec4053_686_1_329 :
    Nat :=
  Nat.add ec4053_686_1_196 ec4053_686_1_259

@[reducible] noncomputable def ec4053_686_1_330 :
    Nat :=
  Nat.add ec4053_686_1_263 ec4053_686_1_182

@[reducible] noncomputable def ec4053_686_1_341 :
    Nat :=
  Nat.add ec4053_686_1_242 ec4053_686_1_257

@[reducible] noncomputable def ec4053_686_1_345 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec4053_686_1_326

@[reducible] noncomputable def ec4053_686_1_347 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec4053_686_1_329

@[reducible] noncomputable def ec4053_686_1_349 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec4053_686_1_330

@[reducible] noncomputable def ec4053_686_1_362 :
    Nat :=
  Nat.add ec4053_686_1_243 ec4053_686_1_284

@[reducible] noncomputable def ec4053_686_1_367 :
    Nat :=
  Nat.add ec4053_686_1_273 ec4053_686_1_271

theorem ec4053_686_1_383 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_350 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_350 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_106 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_140 (ec4053_686_1_350 g)

theorem ec4053_686_1_384 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354

theorem ec4053_686_1_385 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_94 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354

theorem ec4053_686_1_388 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354 ec4053_686_1_94 ec4053_686_1_354 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354

theorem ec4053_686_1_390 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354

theorem ec4053_686_1_391 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_350 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_350 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_106 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_142 (ec4053_686_1_350 g)

theorem ec4053_686_1_392 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_350 g) ec4053_686_1_106 (ec4053_686_1_350 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_159 (ec4053_686_1_350 g)

theorem ec4053_686_1_393 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_350 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_350 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_133 (ec4053_686_1_350 g)

theorem ec4053_686_1_395 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_386 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_386 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_386 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_686_1_386 g)

theorem ec4053_686_1_396 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_386 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_386 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_686_1_386 g)

theorem ec4053_686_1_397 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_389 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_686_1_389

theorem ec4053_686_1_398 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_389 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_389 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_686_1_389

theorem ec4053_686_1_400 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_389 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_686_1_389

theorem ec4053_686_1_402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_386 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_386 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_686_1_386 g)

@[reducible] noncomputable def ec4053_686_1_428 :
    Nat :=
  Nat.add ec4053_686_1_367 ec4053_686_1_223

@[reducible] noncomputable def ec4053_686_1_437 :
    Nat :=
  ec4053_686_1_15 ec4053_686_1_428

theorem ec4053_686_1_450 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408

theorem ec4053_686_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408

theorem ec4053_686_1_456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408 ec4053_686_1_138 ec4053_686_1_408 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408

theorem ec4053_686_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408

theorem ec4053_686_1_458 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_449 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_449 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_449 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_686_1_449

theorem ec4053_686_1_460 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_449 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_449 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_686_1_449

theorem ec4053_686_1_461 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_449 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_449 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_686_1_449

theorem ec4053_686_1_462 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_449 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_449 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_686_1_449

theorem ec4053_686_1_463 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_449 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_449 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_449 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec4053_686_1_449

theorem ec4053_686_1_464 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424

theorem ec4053_686_1_466 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424 ec4053_686_1_105 ec4053_686_1_424 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424

theorem ec4053_686_1_472 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424

theorem ec4053_686_1_474 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424

theorem ec4053_686_1_477 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_470 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_470 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_686_1_470 g)

theorem ec4053_686_1_478 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_473 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_473 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_686_1_473

theorem ec4053_686_1_480 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_473 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_473 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_686_1_473 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec4053_686_1_473

theorem ec4053_686_1_481 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_473 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_473 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_686_1_473

theorem ec4053_686_1_515 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_499 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_499 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_106 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_140 (ec4053_686_1_499 g)

theorem ec4053_686_1_516 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 ec4053_686_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 ec4053_686_1_498) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_686_1_106 d) :=
  ec4053_686_1_140 ec4053_686_1_498

theorem ec4053_686_1_517 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 ec4053_686_1_498 ec4053_686_1_106 ec4053_686_1_498 :=
  ec4053_686_1_159 ec4053_686_1_498

theorem ec4053_686_1_518 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 ec4053_686_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 ec4053_686_1_498) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_106 d) :=
  ec4053_686_1_142 ec4053_686_1_498

theorem ec4053_686_1_519 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 ec4053_686_1_498 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 ec4053_686_1_498 d t :=
  ec4053_686_1_133 ec4053_686_1_498

theorem ec4053_686_1_521 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_499 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_499 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_133 (ec4053_686_1_499 g)

theorem ec4053_686_1_522 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_499 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_499 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_106 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_142 (ec4053_686_1_499 g)

theorem ec4053_686_1_524 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_499 g) ec4053_686_1_106 (ec4053_686_1_499 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_159 (ec4053_686_1_499 g)

theorem ec4053_686_1_527 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_523 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_523 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_523 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_686_1_523 g)

theorem ec4053_686_1_528 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_686_1_520

theorem ec4053_686_1_530 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_523 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_523 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_686_1_523 g)

theorem ec4053_686_1_531 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_523 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_523 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_686_1_523 g)

theorem ec4053_686_1_532 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_520 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_686_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_686_1_520

@[reducible] noncomputable def ec4053_686_1_548 :
    Nat :=
  Nat.add ec4053_686_1_362 ec4053_686_1_437

theorem ec4053_686_1_591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354 ec4053_686_1_58 ec4053_686_1_288 :=
  ec4053_686_1_390 ec4053_686_1_58 ec4053_686_1_30 ec4053_686_1_288 ec4053_686_1_388

theorem ec4053_686_1_592 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_350 g) ec4053_686_1_42 (ec4053_686_1_289 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_393 g ec4053_686_1_42 (ec4053_686_1_34 g) (ec4053_686_1_289 g) (ec4053_686_1_392 g)

theorem ec4053_686_1_620 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408 ec4053_686_1_101 ec4053_686_1_352 :=
  ec4053_686_1_450 ec4053_686_1_101 ec4053_686_1_28 ec4053_686_1_352 ec4053_686_1_456

theorem ec4053_686_1_626 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424 ec4053_686_1_65 ec4053_686_1_374 :=
  ec4053_686_1_464 ec4053_686_1_65 ec4053_686_1_30 ec4053_686_1_374 ec4053_686_1_466

theorem ec4053_686_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_350 g) ec4053_686_1_11 ec4053_686_1_180 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_393 g ec4053_686_1_11 (ec4053_686_1_39 g) ec4053_686_1_180 (ec4053_686_1_592 g)

theorem ec4053_686_1_633 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec4053_686_1_94 ec4053_686_1_354 ec4053_686_1_2 ec4053_686_1_194 :=
  ec4053_686_1_390 ec4053_686_1_2 ec4053_686_1_28 ec4053_686_1_194 ec4053_686_1_591

theorem ec4053_686_1_644 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_499 g) ec4053_686_1_42 ec4053_686_1_446 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_521 g ec4053_686_1_42 (ec4053_686_1_34 g) ec4053_686_1_446 (ec4053_686_1_524 g)

theorem ec4053_686_1_645 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 ec4053_686_1_498 ec4053_686_1_42 ec4053_686_1_446 :=
  ec4053_686_1_519 ec4053_686_1_42 ec4053_686_1_31 ec4053_686_1_446 ec4053_686_1_517

theorem ec4053_686_1_651 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408 ec4053_686_1_57 ec4053_686_1_291 :=
  ec4053_686_1_450 ec4053_686_1_57 ec4053_686_1_29 ec4053_686_1_291 ec4053_686_1_620

theorem ec4053_686_1_653 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec4053_686_1_105 ec4053_686_1_424 ec4053_686_1_13 ec4053_686_1_184 :=
  ec4053_686_1_464 ec4053_686_1_13 ec4053_686_1_301 ec4053_686_1_184 ec4053_686_1_626

theorem ec4053_686_1_666 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408 ec4053_686_1_23 ec4053_686_1_198 :=
  ec4053_686_1_450 ec4053_686_1_23 ec4053_686_1_31 ec4053_686_1_198 ec4053_686_1_651

theorem ec4053_686_1_670 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 ec4053_686_1_498 ec4053_686_1_11 ec4053_686_1_180 :=
  ec4053_686_1_519 ec4053_686_1_11 ec4053_686_1_379 ec4053_686_1_180 ec4053_686_1_645

theorem ec4053_686_1_671 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec4053_686_1_106 (ec4053_686_1_499 g) ec4053_686_1_11 ec4053_686_1_180 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_686_1_521 g ec4053_686_1_11 ec4053_686_1_379 ec4053_686_1_180 (ec4053_686_1_644 g)

theorem ec4053_686_1_676 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec4053_686_1_138 ec4053_686_1_408) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_686_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_686_1_138 (nat_lit 1)) :=
  ec4053_686_1_457 (nat_lit 1) ec4053_686_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec4053_686_1_666

theorem ec4053_686_1_710 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_686_1_705 g T)

theorem ec4053_686_1_711 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4053_686_1_705 g T)

theorem ec4053_686_1_715 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_686_1_705 g T)

theorem ec4053_686_1_716 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_686_1_705 g T)

theorem ec4053_686_1_717 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_686_1_705 g T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_686_1_705 g T) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4053_686_1_705 g T)

lemma row_nonempty (T : ℕ) : Nonempty (g.Row T) :=
  ⟨⟨false, Classical.ofNonempty⟩⟩

theorem ec4053_1551_1_26 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))) (And (@LT.lt.{0} Real Real.instLT (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max.{0} Real Real.instMax (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)

theorem ec4053_1551_1_50 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@Nat.cast.{0} Real Real.instNatCast (@Nat.ceil.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec4053_1551_1_26 g).1

theorem ec4053_1551_1_53 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec4053_1551_1_5 g))) (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec4053_1551_1_5 g)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.cast.{0} Real Real.instNatCast (ec4053_1551_1_5 g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec4053_1551_1_5 g)

@[reducible] noncomputable def ec4053_1551_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_95

@[reducible] noncomputable def ec4053_1551_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_87

@[reducible] noncomputable def ec4053_1551_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_87

@[reducible] noncomputable def ec4053_1551_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_95

@[reducible] noncomputable def ec4053_1551_1_139 :
    Nat :=
  ec4053_1551_1_104 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_141 :
    Nat :=
  ec4053_1551_1_120 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_143 :
    Nat :=
  ec4053_1551_1_116 (nat_lit 1)

theorem ec4053_1551_1_145 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec4053_1551_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec4053_1551_1_95

theorem ec4053_1551_1_147 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec4053_1551_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_1551_1_95 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec4053_1551_1_95

theorem ec4053_1551_1_158 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec4053_1551_1_95) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_1551_1_95 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_95 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec4053_1551_1_95

theorem ec4053_1551_1_160 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) ec4053_1551_1_95), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 s ec4053_1551_1_95 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec4053_1551_1_95

@[reducible] noncomputable def ec4053_1551_1_162 :
    Nat :=
  ec4053_1551_1_99 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_151

@[reducible] noncomputable def ec4053_1551_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_127

@[reducible] noncomputable def ec4053_1551_1_177 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_151

@[reducible] noncomputable def ec4053_1551_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_136

@[reducible] noncomputable def ec4053_1551_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_164

@[reducible] noncomputable def ec4053_1551_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_134

@[reducible] noncomputable def ec4053_1551_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_138

@[reducible] noncomputable def ec4053_1551_1_185 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_138

@[reducible] noncomputable def ec4053_1551_1_187 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_127

@[reducible] noncomputable def ec4053_1551_1_189 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_133

@[reducible] noncomputable def ec4053_1551_1_199 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_132

@[reducible] noncomputable def ec4053_1551_1_200 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_164

@[reducible] noncomputable def ec4053_1551_1_201 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_136

@[reducible] noncomputable def ec4053_1551_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_133

@[reducible] noncomputable def ec4053_1551_1_203 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_132

@[reducible] noncomputable def ec4053_1551_1_205 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_134

@[reducible] noncomputable def ec4053_1551_1_210 :
    Nat :=
  ec4053_1551_1_203 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_213 :
    Nat :=
  ec4053_1551_1_178 (nat_lit 1)

theorem ec4053_1551_1_214 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4053_1551_1_164) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_1551_1_164 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_164 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec4053_1551_1_164

@[reducible] noncomputable def ec4053_1551_1_215 :
    Nat :=
  ec4053_1551_1_183 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_216 :
    Nat :=
  ec4053_1551_1_180 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_218 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_1551_1_162

theorem ec4053_1551_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4053_1551_1_132) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 25508) ec4053_1551_1_132

@[reducible] noncomputable def ec4053_1551_1_220 :
    Nat :=
  ec4053_1551_1_104 ec4053_1551_1_45

theorem ec4053_1551_1_221 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) ec4053_1551_1_127) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 587012) ec4053_1551_1_127 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 587012) ec4053_1551_1_127

@[reducible] noncomputable def ec4053_1551_1_222 :
    Nat :=
  ec4053_1551_1_205 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_224 :
    Nat :=
  ec4053_1551_1_182 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_225 :
    Nat :=
  ec4053_1551_1_99 ec4053_1551_1_6

theorem ec4053_1551_1_226 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4053_1551_1_164) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec4053_1551_1_164

@[reducible] noncomputable def ec4053_1551_1_227 :
    Nat :=
  ec4053_1551_1_175 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_228 :
    Nat :=
  ec4053_1551_1_172 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_230 :
    Nat :=
  ec4053_1551_1_201 (nat_lit 1)

theorem ec4053_1551_1_231 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@Max.max.{0} Real Real.instMax (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_118)) (And (@LE.le.{0} Real Real.instLE ec4053_1551_1_118 (@Max.max.{0} Real Real.instMax (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_118)) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_118 → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_118) ec4053_1551_1_118) (@LE.le.{0} Real Real.instLE ec4053_1551_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @Eq.{1} Real (@Max.max.{0} Real Real.instMax (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_118) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_118

@[reducible] noncomputable def ec4053_1551_1_232 :
    Nat :=
  ec4053_1551_1_120 ec4053_1551_1_6

@[reducible] noncomputable def ec4053_1551_1_234 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec4053_1551_1_141

@[reducible] noncomputable def ec4053_1551_1_235 :
    Nat :=
  ec4053_1551_1_177 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_236 :
    Nat :=
  ec4053_1551_1_199 (nat_lit 1)

theorem ec4053_1551_1_238 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4053_1551_1_132) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 25508) ec4053_1551_1_132

theorem ec4053_1551_1_240 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) ec4053_1551_1_127), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 s ec4053_1551_1_127 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 587012) ec4053_1551_1_127

@[reducible] noncomputable def ec4053_1551_1_241 :
    Nat :=
  ec4053_1551_1_185 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_243 :
    Nat :=
  ec4053_1551_1_187 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_244 :
    Nat :=
  ec4053_1551_1_189 (nat_lit 1)

theorem ec4053_1551_1_245 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4053_1551_1_132) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 25508) ec4053_1551_1_132

theorem ec4053_1551_1_246 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4053_1551_1_132), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 s ec4053_1551_1_132 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 25508) ec4053_1551_1_132

@[reducible] noncomputable def ec4053_1551_1_248 :
    Nat :=
  ec4053_1551_1_200 (nat_lit 1)

theorem ec4053_1551_1_249 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec4053_1551_1_132) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec4053_1551_1_132 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 25508) ec4053_1551_1_132

@[reducible] noncomputable def ec4053_1551_1_253 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_1551_1_139

@[reducible] noncomputable def ec4053_1551_1_254 :
    Nat :=
  ec4053_1551_1_202 (nat_lit 1)

theorem ec4053_1551_1_256 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) ec4053_1551_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 587012) ec4053_1551_1_127

theorem ec4053_1551_1_257 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) ec4053_1551_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 587012) ec4053_1551_1_127

@[reducible] noncomputable def ec4053_1551_1_259 :
    Nat :=
  Nat.mul (nat_lit 3) ec4053_1551_1_143

theorem ec4053_1551_1_261 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4053_1551_1_164) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_1551_1_164 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_164 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec4053_1551_1_164

theorem ec4053_1551_1_265 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) ec4053_1551_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 587012) ec4053_1551_1_127

theorem ec4053_1551_1_266 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4053_1551_1_164), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 s ec4053_1551_1_164 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec4053_1551_1_164

@[reducible] noncomputable def ec4053_1551_1_267 :
    Nat → Nat :=
  Nat.add ec4053_1551_1_216

@[reducible] noncomputable def ec4053_1551_1_270 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_264

@[reducible] noncomputable def ec4053_1551_1_274 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_258

@[reducible] noncomputable def ec4053_1551_1_277 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_258

@[reducible] noncomputable def ec4053_1551_1_281 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_264

@[reducible] noncomputable def ec4053_1551_1_282 :
    Nat :=
  Nat.mul (nat_lit 5865) ec4053_1551_1_254

@[reducible] noncomputable def ec4053_1551_1_283 :
    Nat :=
  Nat.mul (nat_lit 146625) ec4053_1551_1_227

@[reducible] noncomputable def ec4053_1551_1_284 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_1551_1_222

@[reducible] noncomputable def ec4053_1551_1_286 :
    Nat :=
  Nat.mul (nat_lit 20493) ec4053_1551_1_228

@[reducible] noncomputable def ec4053_1551_1_291 :
    Nat :=
  Nat.mul (nat_lit 69) ec4053_1551_1_241

@[reducible] noncomputable def ec4053_1551_1_294 :
    Nat :=
  ec4053_1551_1_201 ec4053_1551_1_38

@[reducible] noncomputable def ec4053_1551_1_297 :
    Nat :=
  Nat.mul (nat_lit 5865) ec4053_1551_1_236

@[reducible] noncomputable def ec4053_1551_1_298 :
    Nat :=
  ec4053_1551_1_177 ec4053_1551_1_34

@[reducible] noncomputable def ec4053_1551_1_300 :
    Nat :=
  ec4053_1551_1_180 ec4053_1551_1_11

@[reducible] noncomputable def ec4053_1551_1_302 :
    Nat :=
  ec4053_1551_1_182 ec4053_1551_1_31

@[reducible] noncomputable def ec4053_1551_1_305 :
    Nat :=
  ec4053_1551_1_277 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_306 :
    Nat :=
  ec4053_1551_1_178 ec4053_1551_1_38

@[reducible] noncomputable def ec4053_1551_1_307 :
    Nat :=
  Nat.mul (nat_lit 146625) ec4053_1551_1_243

@[reducible] noncomputable def ec4053_1551_1_313 :
    Nat :=
  ec4053_1551_1_205 ec4053_1551_1_31

@[reducible] noncomputable def ec4053_1551_1_314 :
    Nat :=
  ec4053_1551_1_203 ec4053_1551_1_16

@[reducible] noncomputable def ec4053_1551_1_315 :
    Nat :=
  ec4053_1551_1_202 ec4053_1551_1_14

@[reducible] noncomputable def ec4053_1551_1_316 :
    Nat :=
  Nat.mul (nat_lit 69) ec4053_1551_1_230

@[reducible] noncomputable def ec4053_1551_1_320 :
    Nat :=
  ec4053_1551_1_185 ec4053_1551_1_17

@[reducible] noncomputable def ec4053_1551_1_321 :
    Nat :=
  ec4053_1551_1_281 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_322 :
    Nat :=
  ec4053_1551_1_183 ec4053_1551_1_17

@[reducible] noncomputable def ec4053_1551_1_325 :
    Nat :=
  ec4053_1551_1_175 ec4053_1551_1_21

@[reducible] noncomputable def ec4053_1551_1_327 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_1551_1_220

@[reducible] noncomputable def ec4053_1551_1_328 :
    Nat :=
  ec4053_1551_1_189 ec4053_1551_1_14

@[reducible] noncomputable def ec4053_1551_1_330 :
    Nat :=
  ec4053_1551_1_199 ec4053_1551_1_16

@[reducible] noncomputable def ec4053_1551_1_331 :
    Nat :=
  ec4053_1551_1_270 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_335 :
    Nat :=
  ec4053_1551_1_274 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_336 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec4053_1551_1_224

@[reducible] noncomputable def ec4053_1551_1_338 :
    Nat :=
  Nat.mul (nat_lit 5865) ec4053_1551_1_210

@[reducible] noncomputable def ec4053_1551_1_339 :
    Nat :=
  ec4053_1551_1_172 ec4053_1551_1_34

@[reducible] noncomputable def ec4053_1551_1_342 :
    Nat :=
  ec4053_1551_1_200 ec4053_1551_1_11

@[reducible] noncomputable def ec4053_1551_1_347 :
    Nat :=
  ec4053_1551_1_187 ec4053_1551_1_21

@[reducible] noncomputable def ec4053_1551_1_351 :
    Nat → Nat :=
  Nat.add ec4053_1551_1_283

@[reducible] noncomputable def ec4053_1551_1_352 :
    Nat → Nat :=
  Nat.add ec4053_1551_1_338

@[reducible] noncomputable def ec4053_1551_1_354 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999998)) ec4053_1551_1_218

@[reducible] noncomputable def ec4053_1551_1_356 :
    Nat :=
  ec4053_1551_1_33 ec4053_1551_1_218

@[reducible] noncomputable def ec4053_1551_1_358 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec4053_1551_1_253

theorem ec4053_1551_1_360 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_76)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec4053_1551_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_76) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_76 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec4053_1551_1_363 :
    Nat :=
  ec4053_1551_1_187 ec4053_1551_1_66

@[reducible] noncomputable def ec4053_1551_1_367 :
    Nat :=
  Nat.mul (nat_lit 100) ec4053_1551_1_322

@[reducible] noncomputable def ec4053_1551_1_368 :
    Nat :=
  ec4053_1551_1_178 ec4053_1551_1_88

@[reducible] noncomputable def ec4053_1551_1_370 :
    Nat :=
  ec4053_1551_1_175 ec4053_1551_1_66

@[reducible] noncomputable def ec4053_1551_1_371 :
    Nat :=
  ec4053_1551_1_200 ec4053_1551_1_98

@[reducible] noncomputable def ec4053_1551_1_372 :
    Nat :=
  Nat.mul (nat_lit 20493) ec4053_1551_1_335

@[reducible] noncomputable def ec4053_1551_1_373 :
    Nat :=
  ec4053_1551_1_177 ec4053_1551_1_81

@[reducible] noncomputable def ec4053_1551_1_376 :
    Nat :=
  ec4053_1551_1_182 ec4053_1551_1_72

@[reducible] noncomputable def ec4053_1551_1_377 :
    Nat :=
  ec4053_1551_1_274 ec4053_1551_1_12

@[reducible] noncomputable def ec4053_1551_1_379 :
    Nat :=
  Nat.mul (nat_lit 594) ec4053_1551_1_294

@[reducible] noncomputable def ec4053_1551_1_380 :
    Nat :=
  Nat.mul (nat_lit 69) ec4053_1551_1_335

@[reducible] noncomputable def ec4053_1551_1_383 :
    Nat :=
  ec4053_1551_1_277 ec4053_1551_1_12

@[reducible] noncomputable def ec4053_1551_1_384 :
    Nat :=
  Nat.mul (nat_lit 64) ec4053_1551_1_347

@[reducible] noncomputable def ec4053_1551_1_385 :
    Nat :=
  ec4053_1551_1_180 ec4053_1551_1_98

@[reducible] noncomputable def ec4053_1551_1_386 :
    Nat :=
  ec4053_1551_1_205 ec4053_1551_1_72

@[reducible] noncomputable def ec4053_1551_1_387 :
    Nat :=
  Nat.mul (nat_lit 256) ec4053_1551_1_330

@[reducible] noncomputable def ec4053_1551_1_390 :
    Nat :=
  ec4053_1551_1_185 ec4053_1551_1_82

@[reducible] noncomputable def ec4053_1551_1_391 :
    Nat :=
  ec4053_1551_1_189 ec4053_1551_1_85

@[reducible] noncomputable def ec4053_1551_1_392 :
    Nat :=
  ec4053_1551_1_172 ec4053_1551_1_81

@[reducible] noncomputable def ec4053_1551_1_393 :
    Nat :=
  ec4053_1551_1_201 ec4053_1551_1_88

@[reducible] noncomputable def ec4053_1551_1_394 :
    Nat :=
  ec4053_1551_1_202 ec4053_1551_1_85

@[reducible] noncomputable def ec4053_1551_1_396 :
    Nat :=
  ec4053_1551_1_183 ec4053_1551_1_82

@[reducible] noncomputable def ec4053_1551_1_397 :
    Nat :=
  ec4053_1551_1_203 ec4053_1551_1_67

@[reducible] noncomputable def ec4053_1551_1_398 :
    Nat :=
  ec4053_1551_1_199 ec4053_1551_1_67

@[reducible] noncomputable def ec4053_1551_1_399 :
    Nat :=
  Nat.mul (nat_lit 100) ec4053_1551_1_306

theorem ec4053_1551_1_402 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec4053_1551_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec4053_1551_1_360 g).2.1

@[reducible] noncomputable def ec4053_1551_1_404 :
    Nat :=
  ec4053_1551_1_33 ec4053_1551_1_284

@[reducible] noncomputable def ec4053_1551_1_408 :
    Nat :=
  Nat.mul (nat_lit 64) ec4053_1551_1_363

@[reducible] noncomputable def ec4053_1551_1_409 :
    Nat :=
  Nat.mul (nat_lit 100) ec4053_1551_1_394

@[reducible] noncomputable def ec4053_1551_1_412 :
    Nat :=
  ec4053_1551_1_274 ec4053_1551_1_86

@[reducible] noncomputable def ec4053_1551_1_413 :
    Nat :=
  Nat.mul (nat_lit 256) ec4053_1551_1_398

@[reducible] noncomputable def ec4053_1551_1_415 :
    Nat :=
  Nat.mul (nat_lit 12800) ec4053_1551_1_373

@[reducible] noncomputable def ec4053_1551_1_417 :
    Nat :=
  Nat.mul (nat_lit 256) ec4053_1551_1_368

@[reducible] noncomputable def ec4053_1551_1_418 :
    Nat :=
  Nat.add ec4053_1551_1_376 (nat_lit 0)

@[reducible] noncomputable def ec4053_1551_1_419 :
    Nat :=
  ec4053_1551_1_277 ec4053_1551_1_86

@[reducible] noncomputable def ec4053_1551_1_421 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_1551_1_392

@[reducible] noncomputable def ec4053_1551_1_423 :
    Nat :=
  Nat.mul (nat_lit 256) ec4053_1551_1_391

@[reducible] noncomputable def ec4053_1551_1_429 :
    Nat :=
  ec4053_1551_1_274 ec4053_1551_1_159

@[reducible] noncomputable def ec4053_1551_1_431 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_1551_1_412

@[reducible] noncomputable def ec4053_1551_1_432 :
    Nat :=
  ec4053_1551_1_277 ec4053_1551_1_159

@[reducible] noncomputable def ec4053_1551_1_437 :
    Nat :=
  Nat.mul (nat_lit 100) ec4053_1551_1_419

@[reducible] noncomputable def ec4053_1551_1_444 :
    Nat :=
  Nat.add ec4053_1551_1_234 ec4053_1551_1_225

@[reducible] noncomputable def ec4053_1551_1_446 :
    Nat :=
  Nat.mul (nat_lit 1280) ec4053_1551_1_432

@[reducible] noncomputable def ec4053_1551_1_450 :
    Nat :=
  ec4053_1551_1_267 ec4053_1551_1_342

@[reducible] noncomputable def ec4053_1551_1_451 :
    Nat :=
  Nat.add ec4053_1551_1_342 ec4053_1551_1_248

@[reducible] noncomputable def ec4053_1551_1_467 :
    Nat :=
  Nat.add ec4053_1551_1_336 ec4053_1551_1_313

@[reducible] noncomputable def ec4053_1551_1_471 :
    Nat :=
  Nat.add ec4053_1551_1_325 ec4053_1551_1_363

@[reducible] noncomputable def ec4053_1551_1_472 :
    Nat :=
  Nat.add ec4053_1551_1_320 ec4053_1551_1_396

@[reducible] noncomputable def ec4053_1551_1_473 :
    Nat :=
  Nat.add ec4053_1551_1_370 ec4053_1551_1_347

@[reducible] noncomputable def ec4053_1551_1_475 :
    Nat :=
  Nat.add ec4053_1551_1_291 ec4053_1551_1_367

@[reducible] noncomputable def ec4053_1551_1_477 :
    Nat :=
  Nat.add ec4053_1551_1_397 ec4053_1551_1_330

@[reducible] noncomputable def ec4053_1551_1_478 :
    Nat :=
  ec4053_1551_1_351 ec4053_1551_1_384

@[reducible] noncomputable def ec4053_1551_1_481 :
    Nat :=
  ec4053_1551_1_352 ec4053_1551_1_387

@[reducible] noncomputable def ec4053_1551_1_482 :
    Nat :=
  Nat.add ec4053_1551_1_302 ec4053_1551_1_386

@[reducible] noncomputable def ec4053_1551_1_483 :
    Nat :=
  Nat.add ec4053_1551_1_314 ec4053_1551_1_398

@[reducible] noncomputable def ec4053_1551_1_484 :
    Nat :=
  Nat.add ec4053_1551_1_316 ec4053_1551_1_399

@[reducible] noncomputable def ec4053_1551_1_488 :
    Nat :=
  ec4053_1551_1_351 ec4053_1551_1_408

@[reducible] noncomputable def ec4053_1551_1_492 :
    Nat :=
  ec4053_1551_1_352 ec4053_1551_1_413

@[reducible] noncomputable def ec4053_1551_1_493 :
    Nat :=
  Nat.add ec4053_1551_1_282 ec4053_1551_1_423

@[reducible] noncomputable def ec4053_1551_1_495 :
    Nat :=
  Nat.add ec4053_1551_1_409 ec4053_1551_1_328

@[reducible] noncomputable def ec4053_1551_1_497 :
    Nat :=
  Nat.add ec4053_1551_1_421 ec4053_1551_1_298

@[reducible] noncomputable def ec4053_1551_1_498 :
    Nat :=
  Nat.add ec4053_1551_1_286 ec4053_1551_1_415

@[reducible] noncomputable def ec4053_1551_1_499 :
    Nat :=
  ec4053_1551_1_44 ec4053_1551_1_471

@[reducible] noncomputable def ec4053_1551_1_501 :
    Nat :=
  ec4053_1551_1_42 ec4053_1551_1_477

@[reducible] noncomputable def ec4053_1551_1_503 :
    Nat :=
  ec4053_1551_1_44 ec4053_1551_1_473

@[reducible] noncomputable def ec4053_1551_1_504 :
    Nat :=
  ec4053_1551_1_10 ec4053_1551_1_472

@[reducible] noncomputable def ec4053_1551_1_507 :
    Nat :=
  ec4053_1551_1_42 ec4053_1551_1_483

@[reducible] noncomputable def ec4053_1551_1_508 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec4053_1551_1_484

@[reducible] noncomputable def ec4053_1551_1_512 :
    Nat :=
  Nat.add ec4053_1551_1_379 ec4053_1551_1_417

@[reducible] noncomputable def ec4053_1551_1_517 :
    Nat :=
  ec4053_1551_1_42 ec4053_1551_1_495

@[reducible] noncomputable def ec4053_1551_1_518 :
    Nat :=
  ec4053_1551_1_19 ec4053_1551_1_498

@[reducible] noncomputable def ec4053_1551_1_523 :
    Nat :=
  ec4053_1551_1_10 ec4053_1551_1_493

@[reducible] noncomputable def ec4053_1551_1_524 :
    Nat :=
  ec4053_1551_1_13 ec4053_1551_1_497

@[reducible] noncomputable def ec4053_1551_1_527 :
    Nat :=
  Nat.add ec4053_1551_1_380 ec4053_1551_1_437

@[reducible] noncomputable def ec4053_1551_1_532 :
    Nat :=
  ec4053_1551_1_10 ec4053_1551_1_512

@[reducible] noncomputable def ec4053_1551_1_536 :
    Nat :=
  Nat.add ec4053_1551_1_372 ec4053_1551_1_446

theorem ec4053_1551_1_537 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 (ec4053_1551_1_490 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_1551_1_95 (ec4053_1551_1_490 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_95 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_158 (ec4053_1551_1_490 g)

@[reducible] noncomputable def ec4053_1551_1_539 :
    Nat :=
  ec4053_1551_1_13 ec4053_1551_1_527

@[reducible] noncomputable def ec4053_1551_1_540 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535

theorem ec4053_1551_1_541 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 (ec4053_1551_1_490 g) ec4053_1551_1_95 (ec4053_1551_1_490 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_160 (ec4053_1551_1_490 g)

theorem ec4053_1551_1_542 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (inst : Preorder.{0} Nat), @PosMulStrictMono.{0} Nat (@MulZeroClass.toMul.{0} Nat Nat.instMulZeroClass) (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) inst → @LT.lt.{0} Nat (@Preorder.toLT.{0} Nat inst) (@OfNat.ofNat.{0} Nat (nat_lit 0) (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))) ec4053_1551_1_3 → @LT.lt.{0} Nat (@Preorder.toLT.{0} Nat inst) (@OfNat.ofNat.{0} Nat (nat_lit 0) (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))) (ec4053_1551_1_506 g) → @LT.lt.{0} Nat (@Preorder.toLT.{0} Nat inst) (@OfNat.ofNat.{0} Nat (nat_lit 0) (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat (@MulZeroClass.toMul.{0} Nat Nat.instMulZeroClass)) ec4053_1551_1_3 (ec4053_1551_1_506 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @mul_pos.{0} Nat Nat.instMulZeroClass ec4053_1551_1_3 (ec4053_1551_1_506 g)

theorem ec4053_1551_1_543 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 (ec4053_1551_1_490 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_1551_1_95 (ec4053_1551_1_490 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_95 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_147 (ec4053_1551_1_490 g)

@[reducible] noncomputable def ec4053_1551_1_544 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535

@[reducible] noncomputable def ec4053_1551_1_545 :
    Nat :=
  Nat.add ec4053_1551_1_431 ec4053_1551_1_429

@[reducible] noncomputable def ec4053_1551_1_546 :
    Nat :=
  ec4053_1551_1_544 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_548 :
    Nat :=
  ec4053_1551_1_540 (nat_lit 1)

@[reducible] noncomputable def ec4053_1551_1_549 :
    Nat :=
  Nat.add ec4053_1551_1_385 ec4053_1551_1_451

@[reducible] noncomputable def ec4053_1551_1_553 :
    Nat :=
  ec4053_1551_1_10 ec4053_1551_1_536

@[reducible] noncomputable def ec4053_1551_1_555 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4053_1551_1_546

@[reducible] noncomputable def ec4053_1551_1_560 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_47

@[reducible] noncomputable def ec4053_1551_1_561 :
    Nat :=
  Nat.mul (nat_lit 69) ec4053_1551_1_548

@[reducible] noncomputable def ec4053_1551_1_563 :
    Nat :=
  Nat.add (nat_lit 0) ec4053_1551_1_546

@[reducible] noncomputable def ec4053_1551_1_564 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_47

@[reducible] noncomputable def ec4053_1551_1_572 :
    Nat :=
  Nat.mul (nat_lit 594) ec4053_1551_1_560

@[reducible] noncomputable def ec4053_1551_1_573 :
    Nat :=
  Nat.add ec4053_1551_1_418 ec4053_1551_1_467

@[reducible] noncomputable def ec4053_1551_1_576 :
    Nat :=
  Nat.mul (nat_lit 1) ec4053_1551_1_564

@[reducible] noncomputable def ec4053_1551_1_577 :
    Nat :=
  Nat.mul (nat_lit 100) ec4053_1551_1_564

@[reducible] noncomputable def ec4053_1551_1_578 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_71

@[reducible] noncomputable def ec4053_1551_1_580 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_71

@[reducible] noncomputable def ec4053_1551_1_582 :
    Nat :=
  Nat.add ec4053_1551_1_404 ec4053_1551_1_482

theorem ec4053_1551_1_584 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526

theorem ec4053_1551_1_585 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_151 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526

@[reducible] noncomputable def ec4053_1551_1_586 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 944311939582)) ec4053_1551_1_563

theorem ec4053_1551_1_589 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_151 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526

theorem ec4053_1551_1_591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526 ec4053_1551_1_151 ec4053_1551_1_526 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526

@[reducible] noncomputable def ec4053_1551_1_592 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_130

theorem ec4053_1551_1_593 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_1551_1_583

@[reducible] noncomputable def ec4053_1551_1_594 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_130

theorem ec4053_1551_1_595 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_583 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_583 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_1551_1_583

theorem ec4053_1551_1_597 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_583 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_1551_1_583

@[reducible] noncomputable def ec4053_1551_1_599 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_250

@[reducible] noncomputable def ec4053_1551_1_600 :
    Nat :=
  Nat.mul (nat_lit 100) ec4053_1551_1_592

@[reducible] noncomputable def ec4053_1551_1_601 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_250

@[reducible] noncomputable def ec4053_1551_1_612 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_301

@[reducible] noncomputable def ec4053_1551_1_613 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_301

theorem ec4053_1551_1_615 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) {c : Nat}, @LT.lt.{0} Nat (@Preorder.toLT.{0} Nat Nat.instPreorder) ec4053_1551_1_74 (ec4053_1551_1_569 g) → @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) c → @LT.lt.{0} Nat (@Preorder.toLT.{0} Nat Nat.instPreorder) ec4053_1551_1_74 c :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @LT.lt.trans_le.{0} Nat Nat.instPreorder ec4053_1551_1_74 (ec4053_1551_1_569 g)

@[reducible] noncomputable def ec4053_1551_1_617 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_401

@[reducible] noncomputable def ec4053_1551_1_620 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_401

theorem ec4053_1551_1_621 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_134 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g)

theorem ec4053_1551_1_623 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g) ec4053_1551_1_134 (ec4053_1551_1_574 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g)

theorem ec4053_1551_1_627 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g)

theorem ec4053_1551_1_628 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_134 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g)

theorem ec4053_1551_1_630 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_626 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_626 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_626 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_1551_1_626 g)

theorem ec4053_1551_1_631 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_626 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_626 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_626 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_626 g)

@[reducible] noncomputable def ec4053_1551_1_632 :
    Nat :=
  Nat.add ec4053_1551_1_545 ec4053_1551_1_383

@[reducible] noncomputable def ec4053_1551_1_633 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_407

@[reducible] noncomputable def ec4053_1551_1_634 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_407

@[reducible] noncomputable def ec4053_1551_1_640 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4053_1551_1_634

@[reducible] noncomputable def ec4053_1551_1_641 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_436

@[reducible] noncomputable def ec4053_1551_1_643 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_436

@[reducible] noncomputable def ec4053_1551_1_645 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127999)) ec4053_1551_1_632

@[reducible] noncomputable def ec4053_1551_1_647 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_445

@[reducible] noncomputable def ec4053_1551_1_648 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_445

@[reducible] noncomputable def ec4053_1551_1_654 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_452

@[reducible] noncomputable def ec4053_1551_1_655 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_452

theorem ec4053_1551_1_657 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_258 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602

theorem ec4053_1551_1_658 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602

theorem ec4053_1551_1_659 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_258 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602

theorem ec4053_1551_1_660 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602 ec4053_1551_1_258 ec4053_1551_1_602 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602

theorem ec4053_1551_1_662 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_656 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_656 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_1551_1_656

theorem ec4053_1551_1_663 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_656 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_656 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_656 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4053_1551_1_656

theorem ec4053_1551_1_664 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_656 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_656 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_656 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_1551_1_656

theorem ec4053_1551_1_665 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_656 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_656 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_1551_1_656

theorem ec4053_1551_1_666 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_656 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_656 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_1551_1_656

theorem ec4053_1551_1_668 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624

theorem ec4053_1551_1_669 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_136 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622

theorem ec4053_1551_1_672 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2449424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2449424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_133 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g)

theorem ec4053_1551_1_673 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g) ec4053_1551_1_133 (ec4053_1551_1_625 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g)

@[reducible] noncomputable def ec4053_1551_1_674 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_464

@[reducible] noncomputable def ec4053_1551_1_675 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_464

theorem ec4053_1551_1_676 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624

theorem ec4053_1551_1_677 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624 ec4053_1551_1_138 ec4053_1551_1_624 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624

theorem ec4053_1551_1_678 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2449424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2449424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_133 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g)

theorem ec4053_1551_1_680 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2449424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2449424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2449424) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g)

theorem ec4053_1551_1_682 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_136 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622

theorem ec4053_1551_1_683 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_138 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624

theorem ec4053_1551_1_684 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622

theorem ec4053_1551_1_685 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622 ec4053_1551_1_136 ec4053_1551_1_622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622

theorem ec4053_1551_1_686 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_671 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_671 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_1551_1_671

theorem ec4053_1551_1_687 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_671 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_671 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_1551_1_671

theorem ec4053_1551_1_688 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_671 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_671 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_1551_1_671

theorem ec4053_1551_1_689 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_670 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_670 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_670 g)

theorem ec4053_1551_1_690 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_679 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_679 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_1551_1_679

theorem ec4053_1551_1_691 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_670 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_670 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_670 g)

theorem ec4053_1551_1_692 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_679 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_679 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_1551_1_679

theorem ec4053_1551_1_693 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_670 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_670 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_670 g)

theorem ec4053_1551_1_694 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 ec4053_1551_1_644 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_1551_1_95 ec4053_1551_1_644) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_95 d) :=
  ec4053_1551_1_158 ec4053_1551_1_644

@[reducible] noncomputable def ec4053_1551_1_695 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_480

theorem ec4053_1551_1_696 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 ec4053_1551_1_644 ec4053_1551_1_95 ec4053_1551_1_644 :=
  ec4053_1551_1_160 ec4053_1551_1_644

@[reducible] noncomputable def ec4053_1551_1_697 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_480

theorem ec4053_1551_1_699 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 ec4053_1551_1_644 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_1551_1_95 ec4053_1551_1_644) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_95 d) :=
  ec4053_1551_1_147 ec4053_1551_1_644

@[reducible] noncomputable def ec4053_1551_1_702 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_489

theorem ec4053_1551_1_703 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_646 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_646 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_127 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_256 (ec4053_1551_1_646 g)

theorem ec4053_1551_1_704 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_646 g) ec4053_1551_1_127 (ec4053_1551_1_646 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_240 (ec4053_1551_1_646 g)

theorem ec4053_1551_1_707 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_646 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_646 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_127 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_265 (ec4053_1551_1_646 g)

@[reducible] noncomputable def ec4053_1551_1_708 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_489

theorem ec4053_1551_1_709 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_646 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_646 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_257 (ec4053_1551_1_646 g)

theorem ec4053_1551_1_713 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_701 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_701 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_701 g)

theorem ec4053_1551_1_714 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_701 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_701 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_701 g)

@[reducible] noncomputable def ec4053_1551_1_715 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_1551_1_702

@[reducible] noncomputable def ec4053_1551_1_716 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_509

@[reducible] noncomputable def ec4053_1551_1_717 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_509

@[reducible] noncomputable def ec4053_1551_1_718 :
    Nat :=
  ec4053_1551_1_544 ec4053_1551_1_530

theorem ec4053_1551_1_719 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_164 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_261 (ec4053_1551_1_661 g)

@[reducible] noncomputable def ec4053_1551_1_722 :
    Nat :=
  ec4053_1551_1_540 ec4053_1551_1_530

theorem ec4053_1551_1_724 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_164 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_214 (ec4053_1551_1_661 g)

theorem ec4053_1551_1_726 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_226 (ec4053_1551_1_661 g)

theorem ec4053_1551_1_727 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g) ec4053_1551_1_164 (ec4053_1551_1_661 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_266 (ec4053_1551_1_661 g)

@[reducible] noncomputable def ec4053_1551_1_728 :
    Nat :=
  Nat.mul (nat_lit 10) ec4053_1551_1_722

@[reducible] noncomputable def ec4053_1551_1_729 :
    Nat :=
  Nat.mul (nat_lit 256) ec4053_1551_1_718

theorem ec4053_1551_1_733 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_656 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_1551_1_100) ec4053_1551_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_656 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4053_1551_1_100)) (Nat.mul n ec4053_1551_1_335) :=
  ec4053_1551_1_662 ec4053_1551_1_100 ec4053_1551_1_335

theorem ec4053_1551_1_735 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 ec4053_1551_1_721 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132 ec4053_1551_1_721) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_132 d) :=
  ec4053_1551_1_238 ec4053_1551_1_721

theorem ec4053_1551_1_736 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 ec4053_1551_1_721 ec4053_1551_1_132 ec4053_1551_1_721 :=
  ec4053_1551_1_246 ec4053_1551_1_721

theorem ec4053_1551_1_737 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 (ec4053_1551_1_720 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132 (ec4053_1551_1_720 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_132 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_245 (ec4053_1551_1_720 g)

theorem ec4053_1551_1_738 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 ec4053_1551_1_721 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132 ec4053_1551_1_721) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_132 d) :=
  ec4053_1551_1_245 ec4053_1551_1_721

theorem ec4053_1551_1_740 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 ec4053_1551_1_721 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 ec4053_1551_1_721 d t :=
  ec4053_1551_1_219 ec4053_1551_1_721

theorem ec4053_1551_1_741 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 (ec4053_1551_1_720 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec4053_1551_1_132 (ec4053_1551_1_720 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_132 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_238 (ec4053_1551_1_720 g)

theorem ec4053_1551_1_742 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 (ec4053_1551_1_720 g) ec4053_1551_1_132 (ec4053_1551_1_720 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_246 (ec4053_1551_1_720 g)

theorem ec4053_1551_1_743 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 (ec4053_1551_1_720 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 (ec4053_1551_1_720 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_219 (ec4053_1551_1_720 g)

theorem ec4053_1551_1_745 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_744 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec4053_1551_1_744

theorem ec4053_1551_1_746 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_739 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_739 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_739 g)

theorem ec4053_1551_1_747 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec4053_1551_1_744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_1551_1_744

theorem ec4053_1551_1_750 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_739 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_739 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_739 g)

@[reducible] noncomputable def ec4053_1551_1_753 :
    Nat :=
  Nat.add ec4053_1551_1_561 ec4053_1551_1_577

@[reducible] noncomputable def ec4053_1551_1_755 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13782939506)) ec4053_1551_1_753

@[reducible] noncomputable def ec4053_1551_1_756 :
    Nat :=
  Nat.add ec4053_1551_1_601 ec4053_1551_1_555

@[reducible] noncomputable def ec4053_1551_1_760 :
    Nat :=
  Nat.add ec4053_1551_1_600 ec4053_1551_1_580

@[reducible] noncomputable def ec4053_1551_1_761 :
    Nat :=
  Nat.add ec4053_1551_1_613 ec4053_1551_1_576

@[reducible] noncomputable def ec4053_1551_1_762 :
    Nat :=
  ec4053_1551_1_28 ec4053_1551_1_760

@[reducible] noncomputable def ec4053_1551_1_763 :
    Nat :=
  Nat.add ec4053_1551_1_617 ec4053_1551_1_594

@[reducible] noncomputable def ec4053_1551_1_764 :
    Nat :=
  Nat.add ec4053_1551_1_553 ec4053_1551_1_645

@[reducible] noncomputable def ec4053_1551_1_776 :
    Nat :=
  ec4053_1551_1_28 ec4053_1551_1_763

@[reducible] noncomputable def ec4053_1551_1_777 :
    Nat :=
  Nat.add ec4053_1551_1_641 ec4053_1551_1_594

theorem ec4053_1551_1_778 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 (ec4053_1551_1_490 g) ec4053_1551_1_6 ec4053_1551_1_326 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_145 (ec4053_1551_1_490 g) ec4053_1551_1_6 (ec4053_1551_1_290 g) ec4053_1551_1_326 (ec4053_1551_1_541 g)

@[reducible] noncomputable def ec4053_1551_1_779 :
    Nat :=
  Nat.add ec4053_1551_1_578 ec4053_1551_1_647

@[reducible] noncomputable def ec4053_1551_1_780 :
    Nat :=
  ec4053_1551_1_28 ec4053_1551_1_779

@[reducible] noncomputable def ec4053_1551_1_781 :
    Nat :=
  ec4053_1551_1_18 ec4053_1551_1_777

@[reducible] noncomputable def ec4053_1551_1_782 :
    Nat :=
  Nat.add ec4053_1551_1_675 ec4053_1551_1_576

@[reducible] noncomputable def ec4053_1551_1_783 :
    Nat :=
  Nat.add ec4053_1551_1_620 ec4053_1551_1_633

@[reducible] noncomputable def ec4053_1551_1_784 :
    Nat :=
  Nat.add ec4053_1551_1_560 ec4053_1551_1_708

@[reducible] noncomputable def ec4053_1551_1_785 :
    Nat :=
  Nat.add ec4053_1551_1_674 ec4053_1551_1_594

@[reducible] noncomputable def ec4053_1551_1_786 :
    Nat :=
  ec4053_1551_1_49 ec4053_1551_1_785

@[reducible] noncomputable def ec4053_1551_1_787 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 415236031999)) ec4053_1551_1_784

@[reducible] noncomputable def ec4053_1551_1_790 :
    Nat :=
  Nat.add ec4053_1551_1_572 ec4053_1551_1_729

@[reducible] noncomputable def ec4053_1551_1_791 :
    Nat :=
  Nat.add ec4053_1551_1_648 ec4053_1551_1_655

theorem ec4053_1551_1_792 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526 ec4053_1551_1_81 ec4053_1551_1_449 :=
  ec4053_1551_1_584 ec4053_1551_1_81 ec4053_1551_1_59 ec4053_1551_1_449 ec4053_1551_1_591

@[reducible] noncomputable def ec4053_1551_1_793 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1622015749)) ec4053_1551_1_790

@[reducible] noncomputable def ec4053_1551_1_794 :
    Nat :=
  Nat.add ec4053_1551_1_695 ec4053_1551_1_643

@[reducible] noncomputable def ec4053_1551_1_795 :
    Nat :=
  ec4053_1551_1_28 ec4053_1551_1_791

@[reducible] noncomputable def ec4053_1551_1_797 :
    Nat :=
  ec4053_1551_1_18 ec4053_1551_1_794

theorem ec4053_1551_1_798 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_789 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_789 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_127 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_256 (ec4053_1551_1_789 g)

theorem ec4053_1551_1_799 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_789 g) ec4053_1551_1_127 (ec4053_1551_1_789 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_240 (ec4053_1551_1_789 g)

theorem ec4053_1551_1_800 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_789 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_789 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_127 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_265 (ec4053_1551_1_789 g)

theorem ec4053_1551_1_801 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 587012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_789 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 587012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 587012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_789 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_257 (ec4053_1551_1_789 g)

theorem ec4053_1551_1_803 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_802 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_802 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_802 g)

theorem ec4053_1551_1_804 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_802 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_802 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_802 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_802 g)

theorem ec4053_1551_1_805 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_802 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_802 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_802 g)

@[reducible] noncomputable def ec4053_1551_1_808 :
    Nat :=
  Nat.add ec4053_1551_1_755 ec4053_1551_1_586

@[reducible] noncomputable def ec4053_1551_1_810 :
    Nat :=
  Nat.add ec4053_1551_1_715 ec4053_1551_1_717

@[reducible] noncomputable def ec4053_1551_1_811 :
    Nat :=
  Nat.add ec4053_1551_1_728 ec4053_1551_1_716

@[reducible] noncomputable def ec4053_1551_1_812 :
    Nat :=
  Nat.add ec4053_1551_1_640 ec4053_1551_1_756

theorem ec4053_1551_1_814 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g) ec4053_1551_1_72 (ec4053_1551_1_440 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_627 g ec4053_1551_1_72 (ec4053_1551_1_405 g) (ec4053_1551_1_440 g) (ec4053_1551_1_623 g)

@[reducible] noncomputable def ec4053_1551_1_815 :
    Nat :=
  ec4053_1551_1_18 ec4053_1551_1_811

@[reducible] noncomputable def ec4053_1551_1_816 :
    Nat :=
  ec4053_1551_1_49 ec4053_1551_1_812

theorem ec4053_1551_1_817 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4053_1551_1_95 (ec4053_1551_1_490 g)) ec4053_1551_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_95 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_537 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (ec4053_1551_1_778 g)

@[reducible] noncomputable def ec4053_1551_1_818 :
    Nat :=
  Nat.add ec4053_1551_1_599 ec4053_1551_1_782

@[reducible] noncomputable def ec4053_1551_1_819 :
    Nat :=
  Nat.add ec4053_1551_1_654 ec4053_1551_1_761

@[reducible] noncomputable def ec4053_1551_1_820 :
    Nat :=
  Nat.add ec4053_1551_1_612 ec4053_1551_1_783

@[reducible] noncomputable def ec4053_1551_1_821 :
    Nat :=
  ec4053_1551_1_49 ec4053_1551_1_818

@[reducible] noncomputable def ec4053_1551_1_822 :
    Nat :=
  ec4053_1551_1_28 ec4053_1551_1_819

@[reducible] noncomputable def ec4053_1551_1_823 :
    Nat :=
  ec4053_1551_1_28 ec4053_1551_1_820

theorem ec4053_1551_1_825 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602 ec4053_1551_1_159 ec4053_1551_1_525 :=
  ec4053_1551_1_658 ec4053_1551_1_159 ec4053_1551_1_52 ec4053_1551_1_525 ec4053_1551_1_660

theorem ec4053_1551_1_831 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624 ec4053_1551_1_82 ec4053_1551_1_556 :=
  ec4053_1551_1_676 ec4053_1551_1_82 ec4053_1551_1_51 ec4053_1551_1_556 ec4053_1551_1_677

theorem ec4053_1551_1_832 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622 ec4053_1551_1_88 ec4053_1551_1_558 :=
  ec4053_1551_1_684 ec4053_1551_1_88 ec4053_1551_1_59 ec4053_1551_1_558 ec4053_1551_1_685

theorem ec4053_1551_1_833 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g) ec4053_1551_1_85 (ec4053_1551_1_568 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_680 g ec4053_1551_1_85 (ec4053_1551_1_58 g) (ec4053_1551_1_568 g) (ec4053_1551_1_673 g)

theorem ec4053_1551_1_837 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526 ec4053_1551_1_34 ec4053_1551_1_311 :=
  ec4053_1551_1_584 ec4053_1551_1_34 ec4053_1551_1_52 ec4053_1551_1_311 ec4053_1551_1_792

theorem ec4053_1551_1_838 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4053_1551_1_95 ec4053_1551_1_644 ec4053_1551_1_6 ec4053_1551_1_326 :=
  ec4053_1551_1_145 ec4053_1551_1_644 ec4053_1551_1_6 ec4053_1551_1_552 ec4053_1551_1_326 ec4053_1551_1_696

theorem ec4053_1551_1_839 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec4053_1551_1_208 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_260 ec4053_1551_1_552 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec4053_1551_1_552 ec4053_1551_1_208 ec4053_1551_1_748) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g)

theorem ec4053_1551_1_841 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_646 g) ec4053_1551_1_66 (ec4053_1551_1_469 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_709 g ec4053_1551_1_66 (ec4053_1551_1_456 g) (ec4053_1551_1_469 g) (ec4053_1551_1_704 g)

theorem ec4053_1551_1_870 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g) ec4053_1551_1_98 (ec4053_1551_1_496 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_726 g ec4053_1551_1_98 (ec4053_1551_1_457 g) (ec4053_1551_1_496 g) (ec4053_1551_1_727 g)

@[reducible] noncomputable def ec4053_1551_1_871 :
    Nat :=
  Nat.add ec4053_1551_1_810 ec4053_1551_1_697

@[reducible] noncomputable def ec4053_1551_1_872 :
    Nat :=
  ec4053_1551_1_18 ec4053_1551_1_871

theorem ec4053_1551_1_877 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g) ec4053_1551_1_31 ec4053_1551_1_337 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_627 g ec4053_1551_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_337 (ec4053_1551_1_814 g)

@[reducible] noncomputable def ec4053_1551_1_878 :
    Nat :=
  Nat.add ec4053_1551_1_781 ec4053_1551_1_786

@[reducible] noncomputable def ec4053_1551_1_879 :
    Nat :=
  Nat.add ec4053_1551_1_762 ec4053_1551_1_797

@[reducible] noncomputable def ec4053_1551_1_880 :
    Nat :=
  Nat.add ec4053_1551_1_780 ec4053_1551_1_795

theorem ec4053_1551_1_881 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 (ec4053_1551_1_720 g) ec4053_1551_1_67 ec4053_1551_1_653 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_743 g ec4053_1551_1_67 (ec4053_1551_1_58 g) ec4053_1551_1_653 (ec4053_1551_1_742 g)

theorem ec4053_1551_1_882 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 ec4053_1551_1_721 ec4053_1551_1_67 ec4053_1551_1_653 :=
  ec4053_1551_1_740 ec4053_1551_1_67 ec4053_1551_1_60 ec4053_1551_1_653 ec4053_1551_1_736

theorem ec4053_1551_1_884 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602 ec4053_1551_1_86 ec4053_1551_1_447 :=
  ec4053_1551_1_658 ec4053_1551_1_86 ec4053_1551_1_51 ec4053_1551_1_447 ec4053_1551_1_825

@[reducible] noncomputable def ec4053_1551_1_885 :
    Nat :=
  Nat.add ec4053_1551_1_815 ec4053_1551_1_793

theorem ec4053_1551_1_886 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g) ec4053_1551_1_14 ec4053_1551_1_319 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_680 g ec4053_1551_1_14 (ec4053_1551_1_456 g) ec4053_1551_1_319 (ec4053_1551_1_833 g)

theorem ec4053_1551_1_887 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624 ec4053_1551_1_17 ec4053_1551_1_287 :=
  ec4053_1551_1_676 ec4053_1551_1_17 ec4053_1551_1_453 ec4053_1551_1_287 ec4053_1551_1_831

theorem ec4053_1551_1_888 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622 ec4053_1551_1_38 ec4053_1551_1_318 :=
  ec4053_1551_1_684 ec4053_1551_1_38 ec4053_1551_1_453 ec4053_1551_1_318 ec4053_1551_1_832

theorem ec4053_1551_1_889 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_646 g) ec4053_1551_1_21 ec4053_1551_1_289 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_709 g ec4053_1551_1_21 (ec4053_1551_1_179 g) ec4053_1551_1_289 (ec4053_1551_1_841 g)

theorem ec4053_1551_1_891 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g)) (ec4053_1551_1_290 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_164 ec4053_1551_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_724 g ec4053_1551_1_11 (ec4053_1551_1_290 g) ec4053_1551_1_308 (ec4053_1551_1_870 g)

theorem ec4053_1551_1_892 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g) ec4053_1551_1_11 ec4053_1551_1_308 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_726 g ec4053_1551_1_11 (ec4053_1551_1_290 g) ec4053_1551_1_308 (ec4053_1551_1_870 g)

@[reducible] noncomputable def ec4053_1551_1_893 :
    Nat :=
  Nat.add ec4053_1551_1_816 ec4053_1551_1_823

@[reducible] noncomputable def ec4053_1551_1_894 :
    Nat :=
  Nat.add ec4053_1551_1_822 ec4053_1551_1_821

@[reducible] noncomputable def ec4053_1551_1_896 :
    Nat :=
  Nat.add ec4053_1551_1_872 ec4053_1551_1_787

theorem ec4053_1551_1_897 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602 ec4053_1551_1_12 ec4053_1551_1_292 :=
  ec4053_1551_1_658 ec4053_1551_1_12 ec4053_1551_1_60 ec4053_1551_1_292 ec4053_1551_1_884

@[reducible] noncomputable def ec4053_1551_1_899 :
    Nat :=
  Nat.add ec4053_1551_1_808 ec4053_1551_1_879

theorem ec4053_1551_1_900 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_789 g) ec4053_1551_1_66 (ec4053_1551_1_469 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_801 g ec4053_1551_1_66 (ec4053_1551_1_749 g) (ec4053_1551_1_469 g) (ec4053_1551_1_799 g)

theorem ec4053_1551_1_901 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 (ec4053_1551_1_720 g) ec4053_1551_1_16 ec4053_1551_1_324 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_743 g ec4053_1551_1_16 ec4053_1551_1_571 ec4053_1551_1_324 (ec4053_1551_1_881 g)

theorem ec4053_1551_1_902 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec4053_1551_1_132 ec4053_1551_1_721 ec4053_1551_1_16 ec4053_1551_1_324 :=
  ec4053_1551_1_740 ec4053_1551_1_16 ec4053_1551_1_571 ec4053_1551_1_324 ec4053_1551_1_882

theorem ec4053_1551_1_903 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_1551_1_100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_258 (nat_lit 1)) :=
  ec4053_1551_1_657 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec4053_1551_1_897

@[reducible] noncomputable def ec4053_1551_1_904 :
    Nat :=
  Nat.add ec4053_1551_1_776 ec4053_1551_1_894

@[reducible] noncomputable def ec4053_1551_1_906 :
    Nat :=
  Nat.add ec4053_1551_1_878 ec4053_1551_1_880

theorem ec4053_1551_1_911 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 587012) ec4053_1551_1_127 (ec4053_1551_1_789 g) ec4053_1551_1_21 ec4053_1551_1_289 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_801 g ec4053_1551_1_21 (ec4053_1551_1_179 g) ec4053_1551_1_289 (ec4053_1551_1_900 g)

@[reducible] noncomputable def ec4053_1551_1_918 :
    Nat :=
  Nat.add ec4053_1551_1_896 ec4053_1551_1_885

theorem ec4053_1551_1_921 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)

theorem ec4053_1551_1_922 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535 d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)

theorem ec4053_1551_1_923 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_535 (ec4053_1551_1_920 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)

theorem ec4053_1551_1_925 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13316954889132) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13316954889132) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13316954889132) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) d t :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)

theorem ec4053_1551_1_926 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec4053_1551_1_924 g)

theorem ec4053_1551_1_927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec4053_1551_1_924 g)

theorem ec4053_1551_1_928 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_924 g)

theorem ec4053_1551_1_929 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_1551_1_924 g)

theorem ec4053_1551_1_930 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add k l) (Bool.or s t) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_924 g)

theorem ec4053_1551_1_931 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add k l) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4053_1551_1_924 g)

theorem ec4053_1551_1_932 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add k l) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_924 g)

theorem ec4053_1551_1_933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4053_1551_1_924 g)

theorem ec4053_1551_1_934 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ n) k) s :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_924 g)

@[reducible] noncomputable def ec4053_1551_1_935 :
    Nat :=
  Nat.add ec4053_1551_1_893 ec4053_1551_1_904

theorem ec4053_1551_1_936 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) ec4053_1551_1_453 ec4053_1551_1_564 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec4053_1551_1_453) (Nat.mul n ec4053_1551_1_564) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_926 g ec4053_1551_1_453 ec4053_1551_1_564

@[reducible] noncomputable def ec4053_1551_1_941 :
    Nat :=
  Nat.add ec4053_1551_1_899 ec4053_1551_1_918

@[reducible] noncomputable def ec4053_1551_1_945 :
    Nat :=
  Nat.add ec4053_1551_1_906 ec4053_1551_1_935

theorem ec4053_1551_1_949 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_552 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec4053_1551_1_95 ec4053_1551_1_644 (Nat.add ec4053_1551_1_356 ec4053_1551_1_444) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_552 (nat_lit 0) ec4053_1551_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec4053_1551_1_698) (ec4053_1551_1_699 ec4053_1551_1_6 ec4053_1551_1_552 ec4053_1551_1_326 ec4053_1551_1_696) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_1551_1_698 ec4053_1551_1_356 ec4053_1551_1_444 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_1551_1_698 ec4053_1551_1_218 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4053_1551_1_698 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_100 (nat_lit 0) ec4053_1551_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec4053_1551_1_698) (ec4053_1551_1_694 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec4053_1551_1_838) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4053_1551_1_698 ec4053_1551_1_208 ec4053_1551_1_552 ec4053_1551_1_234 ec4053_1551_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec4053_1551_1_698 ec4053_1551_1_100 ec4053_1551_1_141 (nat_lit 10000000000) (ec4053_1551_1_699 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec4053_1551_1_838)) (ec4053_1551_1_694 ec4053_1551_1_6 ec4053_1551_1_552 ec4053_1551_1_326 ec4053_1551_1_696) ec4053_1551_1_748))

theorem ec4053_1551_1_950 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_552 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_949 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g)

theorem ec4053_1551_1_951 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4053_1551_1_552) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec4053_1551_1_552 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R_large g) ec4053_1551_1_949

theorem ec4053_1551_1_952 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_76) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (ec4053_1551_1_360 g).1 (ec4053_1551_1_950 g)

theorem ec4053_1551_1_953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_457 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec4053_1551_1_457 g) (ec4053_1551_1_950 g) (ec4053_1551_1_50 g)

theorem ec4053_1551_1_954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_442 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_115 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec4053_1551_1_442 g) (ec4053_1551_1_115 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.n_big g) (ec4053_1551_1_952 g)

theorem ec4053_1551_1_955 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_115 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_442 g) (ec4053_1551_1_115 g) (ec4053_1551_1_952 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.n_big g)

theorem ec4053_1551_1_956 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_470 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_196 (ec4053_1551_1_470 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec4053_1551_1_196 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec4053_1551_1_100 (ec4053_1551_1_457 g) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec4053_1551_1_344 g)).2 (ec4053_1551_1_953 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

theorem ec4053_1551_1_957 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_530 (ec4053_1551_1_919 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_530 ec4053_1551_1_59 (ec4053_1551_1_919 g) (ec4053_1551_1_923 g)

theorem ec4053_1551_1_958 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Nat instLTNat ec4053_1551_1_74 (ec4053_1551_1_344 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Classical.byContradiction (@LT.lt.{0} Nat instLTNat ec4053_1551_1_74 (ec4053_1551_1_344 g)) fun (h : Not (@LT.lt.{0} Nat instLTNat ec4053_1551_1_74 (ec4053_1551_1_344 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 40000000008) ec4053_1551_1_134 (ec4053_1551_1_574 g) (Nat.add ec4053_1551_1_573 ec4053_1551_1_582) (ec4053_1551_1_631 g ec4053_1551_1_573 ec4053_1551_1_582 Bool.false Bool.true (ec4053_1551_1_631 g ec4053_1551_1_418 ec4053_1551_1_467 Bool.false Bool.false (ec4053_1551_1_630 g (ec4053_1551_1_405 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_376 (nat_lit 0) (ec4053_1551_1_621 g ec4053_1551_1_72 (ec4053_1551_1_405 g) (ec4053_1551_1_440 g) (ec4053_1551_1_623 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec4053_1551_1_626 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec4053_1551_1_405 g) ec4053_1551_1_174 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt ec4053_1551_1_74 (ec4053_1551_1_344 g) h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec4053_1551_1_174 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec4053_1551_1_174 ec4053_1551_1_100 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec4053_1551_1_74))))) (ec4053_1551_1_630 g ec4053_1551_1_208 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_336 ec4053_1551_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_626 g) ec4053_1551_1_100 ec4053_1551_1_224 (nat_lit 10000000000) (ec4053_1551_1_621 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (ec4053_1551_1_877 g))) (ec4053_1551_1_628 g ec4053_1551_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_337 (ec4053_1551_1_814 g)) (ec4053_1551_1_839 g))) (ec4053_1551_1_631 g ec4053_1551_1_404 ec4053_1551_1_482 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_626 g) ec4053_1551_1_284 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_626 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_100 (nat_lit 0) ec4053_1551_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4053_1551_1_626 g)) (ec4053_1551_1_628 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (ec4053_1551_1_877 g)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec4053_1551_1_630 g (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec4053_1551_1_405 g) ec4053_1551_1_302 ec4053_1551_1_386 (ec4053_1551_1_621 g ec4053_1551_1_31 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ec4053_1551_1_337 (ec4053_1551_1_814 g)) (ec4053_1551_1_628 g ec4053_1551_1_72 (ec4053_1551_1_405 g) (ec4053_1551_1_440 g) (ec4053_1551_1_623 g)) (ec4053_1551_1_50 g)))) (@Eq.refl.{1} Bool Bool.true)

theorem ec4053_1551_1_959 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Nat instLTNat ec4053_1551_1_74 (ec4053_1551_1_569 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ (by (try delta instLTNat instOfNatNat); exact (ec4053_1551_1_542 g (@PartialOrder.toPreorder.{0} Nat Nat.instPartialOrder) ec4053_1551_1_41 ec4053_1551_1_101 (@ec4053_1551_1_77 Nat.instPartialOrder (ec4053_1551_1_344 g) (@ec4053_1551_1_30 Nat.instPartialOrder Nat.instIsStrictOrderedRing) (@ec4053_1551_1_1 Nat.instPartialOrder Nat.instIsStrictOrderedRing) (ec4053_1551_1_958 g) (ec4053_1551_1_78 g))))

theorem ec4053_1551_1_960 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_509 (ec4053_1551_1_916 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_509 ec4053_1551_1_52 (ec4053_1551_1_916 g) (ec4053_1551_1_957 g)

theorem ec4053_1551_1_961 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_489 (ec4053_1551_1_912 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_489 ec4053_1551_1_51 (ec4053_1551_1_912 g) (ec4053_1551_1_960 g)

theorem ec4053_1551_1_962 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_480 (ec4053_1551_1_908 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_480 ec4053_1551_1_60 (ec4053_1551_1_908 g) (ec4053_1551_1_961 g)

theorem ec4053_1551_1_963 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_464 (ec4053_1551_1_907 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_464 (ec4053_1551_1_374 g) (ec4053_1551_1_907 g) (ec4053_1551_1_962 g)

theorem ec4053_1551_1_964 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_452 (ec4053_1551_1_898 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_452 (ec4053_1551_1_749 g) (ec4053_1551_1_898 g) (ec4053_1551_1_963 g)

theorem ec4053_1551_1_965 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_445 (ec4053_1551_1_895 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_445 (ec4053_1551_1_179 g) (ec4053_1551_1_895 g) (ec4053_1551_1_964 g)

theorem ec4053_1551_1_966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_436 (ec4053_1551_1_883 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_436 ec4053_1551_1_571 (ec4053_1551_1_883 g) (ec4053_1551_1_965 g)

theorem ec4053_1551_1_967 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (ec4053_1551_1_58 g) ec4053_1551_1_594 → @LE.le.{0} Real Real.instLE ec4053_1551_1_571 (ec4053_1551_1_58 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_641 ec4053_1551_1_594) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_929 g ec4053_1551_1_571 (ec4053_1551_1_58 g) ec4053_1551_1_641 ec4053_1551_1_594 (ec4053_1551_1_922 g ec4053_1551_1_436 ec4053_1551_1_571 (ec4053_1551_1_883 g) (ec4053_1551_1_965 g))

theorem ec4053_1551_1_968 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_656 (Nat.add ec4053_1551_1_539 ec4053_1551_1_764) (Bool.or Bool.true Bool.true) :=
  ec4053_1551_1_664 ec4053_1551_1_539 ec4053_1551_1_764 Bool.true Bool.true (ec4053_1551_1_665 ec4053_1551_1_527 Bool.true (nat_lit 12799) (ec4053_1551_1_663 ec4053_1551_1_168 ec4053_1551_1_109 ec4053_1551_1_380 ec4053_1551_1_437 (ec4053_1551_1_733 (nat_lit 69) ec4053_1551_1_903) (ec4053_1551_1_666 ec4053_1551_1_51 ec4053_1551_1_419 (nat_lit 100) (ec4053_1551_1_659 ec4053_1551_1_86 ec4053_1551_1_51 ec4053_1551_1_447 ec4053_1551_1_825)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec4053_1551_1_138 ec4053_1551_1_624 (Nat.add ec4053_1551_1_475 ec4053_1551_1_504) ec4053_1551_1_168 ec4053_1551_1_109 (Nat.mul (nat_lit 69) ec4053_1551_1_215) (Nat.mul (nat_lit 100) ec4053_1551_1_390) (ec4053_1551_1_692 ec4053_1551_1_100 ec4053_1551_1_215 (nat_lit 69) (ec4053_1551_1_668 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec4053_1551_1_887)) (ec4053_1551_1_690 ec4053_1551_1_51 ec4053_1551_1_390 (nat_lit 100) (ec4053_1551_1_683 ec4053_1551_1_82 ec4053_1551_1_51 ec4053_1551_1_556 ec4053_1551_1_677)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_1551_1_679 ec4053_1551_1_475 ec4053_1551_1_504 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4053_1551_1_679 ec4053_1551_1_168 ec4053_1551_1_468 ec4053_1551_1_291 ec4053_1551_1_367 (ec4053_1551_1_690 ec4053_1551_1_100 ec4053_1551_1_241 (nat_lit 69) (ec4053_1551_1_683 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec4053_1551_1_887)) (ec4053_1551_1_692 ec4053_1551_1_453 ec4053_1551_1_322 (nat_lit 100) (ec4053_1551_1_668 ec4053_1551_1_17 ec4053_1551_1_453 ec4053_1551_1_287 ec4053_1551_1_831)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_1551_1_679 ec4053_1551_1_472 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4053_1551_1_679 ec4053_1551_1_453 ec4053_1551_1_51 ec4053_1551_1_320 ec4053_1551_1_396 (ec4053_1551_1_683 ec4053_1551_1_17 ec4053_1551_1_453 ec4053_1551_1_287 ec4053_1551_1_831) (ec4053_1551_1_668 ec4053_1551_1_82 ec4053_1551_1_51 ec4053_1551_1_556 ec4053_1551_1_677) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec4053_1551_1_664 ec4053_1551_1_553 ec4053_1551_1_645 Bool.true Bool.false (ec4053_1551_1_665 ec4053_1551_1_536 Bool.true (nat_lit 99) (ec4053_1551_1_663 ec4053_1551_1_197 ec4053_1551_1_110 ec4053_1551_1_372 ec4053_1551_1_446 (ec4053_1551_1_733 (nat_lit 20493) ec4053_1551_1_903) (ec4053_1551_1_666 ec4053_1551_1_52 ec4053_1551_1_432 (nat_lit 1280) (ec4053_1551_1_659 ec4053_1551_1_159 ec4053_1551_1_52 ec4053_1551_1_525 ec4053_1551_1_660)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1382920) ec4053_1551_1_151 ec4053_1551_1_526 (Nat.add ec4053_1551_1_518 ec4053_1551_1_524) ec4053_1551_1_197 ec4053_1551_1_110 (Nat.mul (nat_lit 20493) ec4053_1551_1_235) (Nat.mul (nat_lit 1280) ec4053_1551_1_339) (ec4053_1551_1_597 ec4053_1551_1_100 ec4053_1551_1_235 (nat_lit 20493) (ec4053_1551_1_589 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec4053_1551_1_837)) (ec4053_1551_1_593 ec4053_1551_1_52 ec4053_1551_1_339 (nat_lit 1280) (ec4053_1551_1_585 ec4053_1551_1_34 ec4053_1551_1_52 ec4053_1551_1_311 ec4053_1551_1_792)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_1551_1_583 ec4053_1551_1_518 ec4053_1551_1_524 Bool.true Bool.false (ec4053_1551_1_595 ec4053_1551_1_498 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4053_1551_1_583 ec4053_1551_1_197 ec4053_1551_1_119 ec4053_1551_1_286 ec4053_1551_1_415 (ec4053_1551_1_593 ec4053_1551_1_100 ec4053_1551_1_228 (nat_lit 20493) (ec4053_1551_1_585 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec4053_1551_1_837)) (ec4053_1551_1_597 ec4053_1551_1_59 ec4053_1551_1_373 (nat_lit 12800) (ec4053_1551_1_589 ec4053_1551_1_81 ec4053_1551_1_59 ec4053_1551_1_449 ec4053_1551_1_591)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec4053_1551_1_136 ec4053_1551_1_622 (Nat.add ec4053_1551_1_508 ec4053_1551_1_532) ec4053_1551_1_197 ec4053_1551_1_119 (Nat.mul (nat_lit 20493) ec4053_1551_1_213) (Nat.mul (nat_lit 12800) ec4053_1551_1_393) (ec4053_1551_1_687 ec4053_1551_1_100 ec4053_1551_1_213 (nat_lit 20493) (ec4053_1551_1_669 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec4053_1551_1_888)) (ec4053_1551_1_688 ec4053_1551_1_59 ec4053_1551_1_393 (nat_lit 12800) (ec4053_1551_1_682 ec4053_1551_1_88 ec4053_1551_1_59 ec4053_1551_1_558 ec4053_1551_1_685)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_1551_1_671 ec4053_1551_1_508 ec4053_1551_1_532 Bool.true Bool.false (ec4053_1551_1_686 ec4053_1551_1_484 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4053_1551_1_671 ec4053_1551_1_168 ec4053_1551_1_468 ec4053_1551_1_316 ec4053_1551_1_399 (ec4053_1551_1_688 ec4053_1551_1_100 ec4053_1551_1_230 (nat_lit 69) (ec4053_1551_1_682 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec4053_1551_1_888)) (ec4053_1551_1_687 ec4053_1551_1_453 ec4053_1551_1_306 (nat_lit 100) (ec4053_1551_1_669 ec4053_1551_1_38 ec4053_1551_1_453 ec4053_1551_1_318 ec4053_1551_1_832)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec4053_1551_1_686 ec4053_1551_1_512 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec4053_1551_1_671 ec4053_1551_1_463 ec4053_1551_1_113 ec4053_1551_1_379 ec4053_1551_1_417 (ec4053_1551_1_688 ec4053_1551_1_453 ec4053_1551_1_294 (nat_lit 594) (ec4053_1551_1_682 ec4053_1551_1_38 ec4053_1551_1_453 ec4053_1551_1_318 ec4053_1551_1_832)) (ec4053_1551_1_687 ec4053_1551_1_59 ec4053_1551_1_368 (nat_lit 256) (ec4053_1551_1_669 ec4053_1551_1_88 ec4053_1551_1_59 ec4053_1551_1_558 ec4053_1551_1_685)) ec4053_1551_1_361)))))) (ec4053_1551_1_595 ec4053_1551_1_497 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4053_1551_1_583 ec4053_1551_1_117 ec4053_1551_1_52 ec4053_1551_1_421 ec4053_1551_1_298 (ec4053_1551_1_593 ec4053_1551_1_59 ec4053_1551_1_392 (nat_lit 10) (ec4053_1551_1_585 ec4053_1551_1_81 ec4053_1551_1_59 ec4053_1551_1_449 ec4053_1551_1_591)) (ec4053_1551_1_589 ec4053_1551_1_34 ec4053_1551_1_52 ec4053_1551_1_311 ec4053_1551_1_792) ec4053_1551_1_206)))))) (ec4053_1551_1_665 ec4053_1551_1_632 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4053_1551_1_656 ec4053_1551_1_293 ec4053_1551_1_60 ec4053_1551_1_545 ec4053_1551_1_383 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec4053_1551_1_656 ec4053_1551_1_103 ec4053_1551_1_52 ec4053_1551_1_431 ec4053_1551_1_429 (ec4053_1551_1_662 ec4053_1551_1_51 ec4053_1551_1_412 (nat_lit 10) (ec4053_1551_1_657 ec4053_1551_1_86 ec4053_1551_1_51 ec4053_1551_1_447 ec4053_1551_1_825)) (ec4053_1551_1_657 ec4053_1551_1_159 ec4053_1551_1_52 ec4053_1551_1_525 ec4053_1551_1_660)) (ec4053_1551_1_659 ec4053_1551_1_12 ec4053_1551_1_60 ec4053_1551_1_292 ec4053_1551_1_884) ec4053_1551_1_353)))

theorem ec4053_1551_1_969 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_1551_1_485 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535 ec4053_1551_1_407) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_922 g ec4053_1551_1_407 (ec4053_1551_1_485 g) (ec4053_1551_1_873 g) (ec4053_1551_1_966 g)

theorem ec4053_1551_1_970 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_407 (ec4053_1551_1_873 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_407 (ec4053_1551_1_485 g) (ec4053_1551_1_873 g) (ec4053_1551_1_966 g)

theorem ec4053_1551_1_971 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (ec4053_1551_1_485 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535 ec4053_1551_1_407) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_921 g ec4053_1551_1_407 (ec4053_1551_1_485 g) (ec4053_1551_1_873 g) (ec4053_1551_1_966 g)

theorem ec4053_1551_1_972 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4053_1551_1_485 g))) (Nat.mul (nat_lit 65536) ec4053_1551_1_634) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_928 g (ec4053_1551_1_485 g) ec4053_1551_1_634 (nat_lit 65536) (ec4053_1551_1_969 g)

theorem ec4053_1551_1_973 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_401 (ec4053_1551_1_836 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_401 (ec4053_1551_1_280 g) (ec4053_1551_1_836 g) (ec4053_1551_1_970 g)

theorem ec4053_1551_1_974 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (ec4053_1551_1_280 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535 ec4053_1551_1_401) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_921 g ec4053_1551_1_401 (ec4053_1551_1_280 g) (ec4053_1551_1_836 g) (ec4053_1551_1_970 g)

theorem ec4053_1551_1_975 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_1551_1_280 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535 ec4053_1551_1_401) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_922 g ec4053_1551_1_401 (ec4053_1551_1_280 g) (ec4053_1551_1_836 g) (ec4053_1551_1_970 g)

theorem ec4053_1551_1_976 :
    @LT.lt.{0} Real Real.instLT ec4053_1551_1_204 ec4053_1551_1_107 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17874000) ec4053_1551_1_258 ec4053_1551_1_602 (Nat.add ec4053_1551_1_539 ec4053_1551_1_764) ec4053_1551_1_204 ec4053_1551_1_107 (Nat.mul (nat_lit 5865) ec4053_1551_1_305) (Nat.mul (nat_lit 256) ec4053_1551_1_377) (ec4053_1551_1_666 ec4053_1551_1_100 ec4053_1551_1_305 (nat_lit 5865) (ec4053_1551_1_659 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec4053_1551_1_897)) (ec4053_1551_1_662 ec4053_1551_1_60 ec4053_1551_1_377 (nat_lit 256) (ec4053_1551_1_657 ec4053_1551_1_12 ec4053_1551_1_60 ec4053_1551_1_292 ec4053_1551_1_884)) (nat_lit 499) (@Eq.refl.{1} Bool Bool.true) ec4053_1551_1_968

theorem ec4053_1551_1_977 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_470 g) ec4053_1551_1_190) ec4053_1551_1_756 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4053_1551_1_485 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_470 g) ec4053_1551_1_190) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_640 ec4053_1551_1_756) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_932 g (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4053_1551_1_485 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_470 g) ec4053_1551_1_190) ec4053_1551_1_640 ec4053_1551_1_756 (ec4053_1551_1_972 g)

theorem ec4053_1551_1_978 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (ec4053_1551_1_58 g) ec4053_1551_1_594 → @LE.le.{0} Real Real.instLE (ec4053_1551_1_280 g) (ec4053_1551_1_58 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_617 ec4053_1551_1_594) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_929 g (ec4053_1551_1_280 g) (ec4053_1551_1_58 g) ec4053_1551_1_617 ec4053_1551_1_594 (ec4053_1551_1_975 g)

theorem ec4053_1551_1_979 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (ec4053_1551_1_485 g) ec4053_1551_1_633 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_280 g) (ec4053_1551_1_485 g)) (Nat.add ec4053_1551_1_620 ec4053_1551_1_633) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_933 g (ec4053_1551_1_280 g) (ec4053_1551_1_485 g) ec4053_1551_1_620 ec4053_1551_1_633 (ec4053_1551_1_974 g)

theorem ec4053_1551_1_980 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (ec4053_1551_1_590 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535 ec4053_1551_1_301) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_921 g ec4053_1551_1_301 (ec4053_1551_1_590 g) (ec4053_1551_1_796 g) (ec4053_1551_1_973 g)

theorem ec4053_1551_1_981 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_301 (ec4053_1551_1_796 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_301 (ec4053_1551_1_590 g) (ec4053_1551_1_796 g) (ec4053_1551_1_973 g)

theorem ec4053_1551_1_982 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_1551_1_590 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535 ec4053_1551_1_301) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_922 g ec4053_1551_1_301 (ec4053_1551_1_590 g) (ec4053_1551_1_796 g) (ec4053_1551_1_973 g)

theorem ec4053_1551_1_983 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_744 (Nat.add ec4053_1551_1_338 ec4053_1551_1_413) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec4053_1551_1_744 ec4053_1551_1_204 ec4053_1551_1_107 ec4053_1551_1_338 ec4053_1551_1_413 (ec4053_1551_1_747 ec4053_1551_1_100 ec4053_1551_1_210 (nat_lit 5865) (ec4053_1551_1_735 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec4053_1551_1_902)) (ec4053_1551_1_745 ec4053_1551_1_60 ec4053_1551_1_398 (nat_lit 256) (ec4053_1551_1_738 ec4053_1551_1_67 ec4053_1551_1_60 ec4053_1551_1_653 ec4053_1551_1_736)) ec4053_1551_1_976

theorem ec4053_1551_1_984 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_744 ec4053_1551_1_501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_744 (Nat.add ec4053_1551_1_492 ec4053_1551_1_501) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec4053_1551_1_744 ec4053_1551_1_492 ec4053_1551_1_501 Bool.true Bool.false ec4053_1551_1_983

theorem ec4053_1551_1_985 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_1551_1_470 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535 ec4053_1551_1_250) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_922 g ec4053_1551_1_250 (ec4053_1551_1_470 g) (ec4053_1551_1_754 g) (ec4053_1551_1_981 g)

theorem ec4053_1551_1_986 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_250 (ec4053_1551_1_754 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_250 (ec4053_1551_1_470 g) (ec4053_1551_1_754 g) (ec4053_1551_1_981 g)

theorem ec4053_1551_1_987 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (ec4053_1551_1_470 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535 ec4053_1551_1_250) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_921 g ec4053_1551_1_250 (ec4053_1551_1_470 g) (ec4053_1551_1_754 g) (ec4053_1551_1_981 g)

theorem ec4053_1551_1_988 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) ec4053_1551_1_462 ec4053_1551_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_590 g) ec4053_1551_1_462) (Nat.add ec4053_1551_1_613 ec4053_1551_1_576) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_933 g (ec4053_1551_1_590 g) ec4053_1551_1_462 ec4053_1551_1_613 ec4053_1551_1_576 (ec4053_1551_1_980 g)

theorem ec4053_1551_1_989 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_280 g) (ec4053_1551_1_485 g)) ec4053_1551_1_783 → @Eq.{1} Real (ec4053_1551_1_590 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_280 g) (ec4053_1551_1_485 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_612 ec4053_1551_1_783) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_927 g (ec4053_1551_1_590 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_280 g) (ec4053_1551_1_485 g)) ec4053_1551_1_612 ec4053_1551_1_783 (ec4053_1551_1_982 g)

theorem ec4053_1551_1_990 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec4053_1551_1_744 (Nat.add ec4053_1551_1_492 ec4053_1551_1_501) (Bool.or Bool.true Bool.false) :=
  ec4053_1551_1_984 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec4053_1551_1_744 ec4053_1551_1_477 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec4053_1551_1_744 ec4053_1551_1_60 ec4053_1551_1_571 ec4053_1551_1_397 ec4053_1551_1_330 (ec4053_1551_1_735 ec4053_1551_1_67 ec4053_1551_1_60 ec4053_1551_1_653 ec4053_1551_1_736) (ec4053_1551_1_738 ec4053_1551_1_16 ec4053_1551_1_571 ec4053_1551_1_324 ec4053_1551_1_882) ec4053_1551_1_732))

theorem ec4053_1551_1_991 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (ec4053_1551_1_58 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535 ec4053_1551_1_130) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_921 g ec4053_1551_1_130 (ec4053_1551_1_58 g) (ec4053_1551_1_725 g) (ec4053_1551_1_986 g)

theorem ec4053_1551_1_992 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_1551_1_58 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535 ec4053_1551_1_130) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_922 g ec4053_1551_1_130 (ec4053_1551_1_58 g) (ec4053_1551_1_725 g) (ec4053_1551_1_986 g)

theorem ec4053_1551_1_993 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_130 (ec4053_1551_1_725 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_130 (ec4053_1551_1_58 g) (ec4053_1551_1_725 g) (ec4053_1551_1_986 g)

theorem ec4053_1551_1_994 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) ec4053_1551_1_190 ec4053_1551_1_555 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_470 g) ec4053_1551_1_190) (Nat.add ec4053_1551_1_601 ec4053_1551_1_555) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_933 g (ec4053_1551_1_470 g) ec4053_1551_1_190 ec4053_1551_1_601 ec4053_1551_1_555 (ec4053_1551_1_987 g)

theorem ec4053_1551_1_995 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_374 g) ec4053_1551_1_462) ec4053_1551_1_782 → @LT.lt.{0} Real Real.instLT (ec4053_1551_1_470 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_374 g) ec4053_1551_1_462) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_599 ec4053_1551_1_782) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_932 g (ec4053_1551_1_470 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_374 g) ec4053_1551_1_462) ec4053_1551_1_599 ec4053_1551_1_782 (ec4053_1551_1_985 g)

theorem ec4053_1551_1_996 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec4053_1551_1_58 g))) (Nat.mul (nat_lit 100) ec4053_1551_1_592) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_928 g (ec4053_1551_1_58 g) ec4053_1551_1_592 (nat_lit 100) (ec4053_1551_1_992 g)

theorem ec4053_1551_1_997 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (ec4053_1551_1_456 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535 ec4053_1551_1_71) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_921 g ec4053_1551_1_71 (ec4053_1551_1_456 g) ec4053_1551_1_562 (ec4053_1551_1_993 g)

theorem ec4053_1551_1_998 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_71 ec4053_1551_1_562 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_71 (ec4053_1551_1_456 g) ec4053_1551_1_562 (ec4053_1551_1_993 g)

theorem ec4053_1551_1_999 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec4053_1551_1_456 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535 ec4053_1551_1_71) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_922 g ec4053_1551_1_71 (ec4053_1551_1_456 g) ec4053_1551_1_562 (ec4053_1551_1_993 g)

theorem ec4053_1551_1_1000 :
    @LT.lt.{0} Real Real.instLT ec4053_1551_1_204 ec4053_1551_1_581 :=
  ec4053_1551_1_249 ec4053_1551_1_721 (Nat.add ec4053_1551_1_492 ec4053_1551_1_501) ec4053_1551_1_204 ec4053_1551_1_581 ec4053_1551_1_297 (Nat.mul (nat_lit 256) ec4053_1551_1_314) (ec4053_1551_1_745 ec4053_1551_1_100 ec4053_1551_1_236 (nat_lit 5865) (ec4053_1551_1_738 (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec4053_1551_1_902)) (ec4053_1551_1_747 ec4053_1551_1_571 ec4053_1551_1_314 (nat_lit 256) (ec4053_1551_1_735 ec4053_1551_1_16 ec4053_1551_1_571 ec4053_1551_1_324 ec4053_1551_1_882)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec4053_1551_1_990

theorem ec4053_1551_1_1001 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_1551_1_453) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535 ec4053_1551_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_922 g ec4053_1551_1_47 ec4053_1551_1_453 ec4053_1551_1_341 (ec4053_1551_1_998 g)

theorem ec4053_1551_1_1002 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) ec4053_1551_1_453 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535 ec4053_1551_1_47) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_921 g ec4053_1551_1_47 ec4053_1551_1_453 ec4053_1551_1_341 (ec4053_1551_1_998 g)

theorem ec4053_1551_1_1003 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g) ec4053_1551_1_47 ec4053_1551_1_341 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_925 g ec4053_1551_1_47 ec4053_1551_1_453 ec4053_1551_1_341 (ec4053_1551_1_998 g)

theorem ec4053_1551_1_1004 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (ec4053_1551_1_456 g) ec4053_1551_1_580 → @Eq.{1} Real (ec4053_1551_1_456 g) (ec4053_1551_1_102 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_600 ec4053_1551_1_580) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_931 g (ec4053_1551_1_102 g) (ec4053_1551_1_456 g) ec4053_1551_1_600 ec4053_1551_1_580 (ec4053_1551_1_996 g)

theorem ec4053_1551_1_1005 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (ec4053_1551_1_179 g) ec4053_1551_1_647 → @LE.le.{0} Real Real.instLE (ec4053_1551_1_456 g) (ec4053_1551_1_179 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_578 ec4053_1551_1_647) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_929 g (ec4053_1551_1_456 g) (ec4053_1551_1_179 g) ec4053_1551_1_578 ec4053_1551_1_647 (ec4053_1551_1_999 g)

theorem ec4053_1551_1_1006 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec4053_1551_1_60 ec4053_1551_1_293 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_810 ec4053_1551_1_697) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_931 g ec4053_1551_1_293 ec4053_1551_1_60 ec4053_1551_1_810 ec4053_1551_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec4053_1551_1_924 g) ec4053_1551_1_103 ec4053_1551_1_52 ec4053_1551_1_715 ec4053_1551_1_717 (ec4053_1551_1_928 g ec4053_1551_1_51 ec4053_1551_1_702 (nat_lit 10) (ec4053_1551_1_922 g ec4053_1551_1_489 ec4053_1551_1_51 (ec4053_1551_1_912 g) (ec4053_1551_1_960 g))) (ec4053_1551_1_922 g ec4053_1551_1_509 ec4053_1551_1_52 (ec4053_1551_1_916 g) (ec4053_1551_1_957 g))) (ec4053_1551_1_921 g ec4053_1551_1_480 ec4053_1551_1_60 (ec4053_1551_1_908 g) (ec4053_1551_1_961 g))

theorem ec4053_1551_1_1007 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_810 ec4053_1551_1_697) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1006 g ec4053_1551_1_353

theorem ec4053_1551_1_1008 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) ec4053_1551_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4053_1551_1_535 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_921 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13316954889132)) (ec4053_1551_1_1003 g)

theorem ec4053_1551_1_1009 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13316954889132) ec4053_1551_1_535 (ec4053_1551_1_920 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4053_1551_1_100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4053_1551_1_535 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_922 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13316954889132)) (ec4053_1551_1_1003 g)

theorem ec4053_1551_1_1010 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4053_1551_1_453) (Nat.mul (nat_lit 100) ec4053_1551_1_564) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_936 g (nat_lit 100) (ec4053_1551_1_1002 g)

theorem ec4053_1551_1_1011 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec4053_1551_1_453) (Nat.mul (nat_lit 1) ec4053_1551_1_564) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_936 g (nat_lit 1) (ec4053_1551_1_1002 g)

theorem ec4053_1551_1_1012 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4053_1551_1_453)) (Nat.mul (nat_lit 594) ec4053_1551_1_560) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_928 g ec4053_1551_1_453 ec4053_1551_1_560 (nat_lit 594) (ec4053_1551_1_1001 g)

theorem ec4053_1551_1_1013 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) ec4053_1551_1_51 ec4053_1551_1_708 → @Eq.{1} Real ec4053_1551_1_51 ec4053_1551_1_453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_560 ec4053_1551_1_708) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_931 g ec4053_1551_1_453 ec4053_1551_1_51 ec4053_1551_1_560 ec4053_1551_1_708 (ec4053_1551_1_1001 g)

theorem ec4053_1551_1_1014 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec4053_1551_1_571 ec4053_1551_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_695 ec4053_1551_1_643) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_931 g ec4053_1551_1_60 ec4053_1551_1_571 ec4053_1551_1_695 ec4053_1551_1_643 (ec4053_1551_1_922 g ec4053_1551_1_480 ec4053_1551_1_60 (ec4053_1551_1_908 g) (ec4053_1551_1_961 g)) (ec4053_1551_1_921 g ec4053_1551_1_436 ec4053_1551_1_571 (ec4053_1551_1_883 g) (ec4053_1551_1_965 g))

theorem ec4053_1551_1_1015 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_739 g) (Nat.add ec4053_1551_1_338 ec4053_1551_1_387) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_739 g) ec4053_1551_1_204 ec4053_1551_1_581 ec4053_1551_1_338 ec4053_1551_1_387 (ec4053_1551_1_746 g ec4053_1551_1_100 ec4053_1551_1_210 (nat_lit 5865) (ec4053_1551_1_741 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec4053_1551_1_901 g))) (ec4053_1551_1_750 g ec4053_1551_1_571 ec4053_1551_1_330 (nat_lit 256) (ec4053_1551_1_737 g ec4053_1551_1_16 ec4053_1551_1_571 ec4053_1551_1_324 (ec4053_1551_1_881 g))) ec4053_1551_1_1000

theorem ec4053_1551_1_1016 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_695 ec4053_1551_1_643) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1014 g ec4053_1551_1_732

theorem ec4053_1551_1_1017 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_739 g) ec4053_1551_1_507 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_739 g) (Nat.add ec4053_1551_1_481 ec4053_1551_1_507) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_739 g) ec4053_1551_1_481 ec4053_1551_1_507 Bool.true Bool.false (ec4053_1551_1_1015 g)

theorem ec4053_1551_1_1018 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 41523603199)) ec4053_1551_1_871) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_871 Bool.false (nat_lit 41523603199) (ec4053_1551_1_1007 g)

theorem ec4053_1551_1_1019 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4053_1551_1_100) (Nat.mul (nat_lit 1048576) ec4053_1551_1_546) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_926 g ec4053_1551_1_100 ec4053_1551_1_546 (nat_lit 1048576) (ec4053_1551_1_1008 g)

theorem ec4053_1551_1_1020 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec4053_1551_1_100)) (Nat.mul (nat_lit 69) ec4053_1551_1_548) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_928 g ec4053_1551_1_100 ec4053_1551_1_548 (nat_lit 69) (ec4053_1551_1_1009 g)

theorem ec4053_1551_1_1021 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) ec4053_1551_1_113 ec4053_1551_1_729 → @LE.le.{0} Real Real.instLE ec4053_1551_1_463 ec4053_1551_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_572 ec4053_1551_1_729) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_929 g ec4053_1551_1_463 ec4053_1551_1_113 ec4053_1551_1_572 ec4053_1551_1_729 (ec4053_1551_1_1012 g)

theorem ec4053_1551_1_1022 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 41523603199)) ec4053_1551_1_794) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_794 Bool.false (nat_lit 41523603199) (ec4053_1551_1_1016 g)

theorem ec4053_1551_1_1023 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_100 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add (nat_lit 0) ec4053_1551_1_546) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_932 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_100 (nat_lit 0) ec4053_1551_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4053_1551_1_924 g)) (ec4053_1551_1_1008 g)

theorem ec4053_1551_1_1024 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add (nat_lit 0) ec4053_1551_1_546) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1023 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec4053_1551_1_1025 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_787 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_872 ec4053_1551_1_787) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_872 ec4053_1551_1_787 Bool.false Bool.false (ec4053_1551_1_1018 g)

theorem ec4053_1551_1_1026 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) ec4053_1551_1_468 ec4053_1551_1_577 → @LT.lt.{0} Real Real.instLT ec4053_1551_1_168 ec4053_1551_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_561 ec4053_1551_1_577) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_932 g ec4053_1551_1_168 ec4053_1551_1_468 ec4053_1551_1_561 ec4053_1551_1_577 (ec4053_1551_1_1020 g)

theorem ec4053_1551_1_1027 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec4053_1551_1_179 g) (ec4053_1551_1_749 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_648 ec4053_1551_1_655) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_932 g (ec4053_1551_1_179 g) (ec4053_1551_1_749 g) ec4053_1551_1_648 ec4053_1551_1_655 (ec4053_1551_1_922 g ec4053_1551_1_445 (ec4053_1551_1_179 g) (ec4053_1551_1_895 g) (ec4053_1551_1_964 g)) (ec4053_1551_1_921 g ec4053_1551_1_452 (ec4053_1551_1_749 g) (ec4053_1551_1_898 g) (ec4053_1551_1_963 g))

theorem ec4053_1551_1_1028 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 944311939582)) ec4053_1551_1_563) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_563 Bool.true (nat_lit 944311939582) (ec4053_1551_1_1024 g)

theorem ec4053_1551_1_1029 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_739 g) (Nat.add ec4053_1551_1_481 ec4053_1551_1_507) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1017 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_739 g) ec4053_1551_1_483 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_1551_1_739 g) ec4053_1551_1_571 (ec4053_1551_1_58 g) ec4053_1551_1_314 ec4053_1551_1_398 (ec4053_1551_1_741 g ec4053_1551_1_16 ec4053_1551_1_571 ec4053_1551_1_324 (ec4053_1551_1_881 g)) (ec4053_1551_1_737 g ec4053_1551_1_67 (ec4053_1551_1_58 g) ec4053_1551_1_653 (ec4053_1551_1_742 g)) (ec4053_1551_1_951 g)))

theorem ec4053_1551_1_1030 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec4053_1551_1_463 ec4053_1551_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_572 ec4053_1551_1_729) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1021 g (ec4053_1551_1_926 g ec4053_1551_1_59 ec4053_1551_1_718 (nat_lit 256) (ec4053_1551_1_921 g ec4053_1551_1_530 ec4053_1551_1_59 (ec4053_1551_1_919 g) (ec4053_1551_1_923 g)))

theorem ec4053_1551_1_1031 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_572 ec4053_1551_1_729) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1030 g ec4053_1551_1_361

theorem ec4053_1551_1_1032 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec4053_1551_1_204 (ec4053_1551_1_121 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_249 (ec4053_1551_1_720 g) (Nat.add ec4053_1551_1_481 ec4053_1551_1_507) ec4053_1551_1_204 (ec4053_1551_1_121 g) ec4053_1551_1_297 (Nat.mul (nat_lit 256) ec4053_1551_1_397) (ec4053_1551_1_750 g ec4053_1551_1_100 ec4053_1551_1_236 (nat_lit 5865) (ec4053_1551_1_737 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec4053_1551_1_901 g))) (ec4053_1551_1_746 g (ec4053_1551_1_58 g) ec4053_1551_1_397 (nat_lit 256) (ec4053_1551_1_741 g ec4053_1551_1_67 (ec4053_1551_1_58 g) ec4053_1551_1_653 (ec4053_1551_1_742 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4053_1551_1_1029 g)

theorem ec4053_1551_1_1033 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 1622015749)) ec4053_1551_1_790) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_790 Bool.false (nat_lit 1622015749) (ec4053_1551_1_1031 g)

theorem ec4053_1551_1_1034 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real ec4053_1551_1_51 ec4053_1551_1_453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_560 ec4053_1551_1_708) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1013 g (ec4053_1551_1_921 g ec4053_1551_1_489 ec4053_1551_1_51 (ec4053_1551_1_912 g) (ec4053_1551_1_960 g))

theorem ec4053_1551_1_1035 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_560 ec4053_1551_1_708) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1034 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec4053_1551_1_1036 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_670 g) (Nat.add ec4053_1551_1_282 ec4053_1551_1_423) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_670 g) ec4053_1551_1_204 (ec4053_1551_1_121 g) ec4053_1551_1_282 ec4053_1551_1_423 (ec4053_1551_1_693 g ec4053_1551_1_100 ec4053_1551_1_254 (nat_lit 5865) (ec4053_1551_1_672 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2449424)) (ec4053_1551_1_886 g))) (ec4053_1551_1_689 g (ec4053_1551_1_58 g) ec4053_1551_1_391 (nat_lit 256) (ec4053_1551_1_678 g ec4053_1551_1_85 (ec4053_1551_1_58 g) (ec4053_1551_1_568 g) (ec4053_1551_1_673 g))) (ec4053_1551_1_1032 g)

theorem ec4053_1551_1_1037 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_670 g) (Nat.mul (Nat.succ (nat_lit 99)) ec4053_1551_1_493) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_691 g ec4053_1551_1_493 Bool.true (nat_lit 99) (ec4053_1551_1_1036 g)

theorem ec4053_1551_1_1038 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_670 g) ec4053_1551_1_517 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_670 g) (Nat.add ec4053_1551_1_523 ec4053_1551_1_517) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_670 g) ec4053_1551_1_523 ec4053_1551_1_517 Bool.true Bool.false (ec4053_1551_1_1037 g)

theorem ec4053_1551_1_1039 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 415236031999)) ec4053_1551_1_784) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_784 Bool.false (nat_lit 415236031999) (ec4053_1551_1_1035 g)

theorem ec4053_1551_1_1040 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec4053_1551_1_374 g) (ec4053_1551_1_58 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_674 ec4053_1551_1_594) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_927 g (ec4053_1551_1_374 g) (ec4053_1551_1_58 g) ec4053_1551_1_674 ec4053_1551_1_594 (ec4053_1551_1_922 g ec4053_1551_1_464 (ec4053_1551_1_374 g) (ec4053_1551_1_907 g) (ec4053_1551_1_962 g)) (ec4053_1551_1_991 g)

theorem ec4053_1551_1_1041 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_674 ec4053_1551_1_594) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1040 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec4053_1551_1_290 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) ((ec4053_1551_1_231 g).2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_169 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec4053_1551_1_78 g)).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.card_le g))))

theorem ec4053_1551_1_1042 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_670 g) (Nat.add ec4053_1551_1_523 ec4053_1551_1_517) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1038 g (ec4053_1551_1_691 g ec4053_1551_1_495 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec4053_1551_1_670 g) (ec4053_1551_1_102 g) (ec4053_1551_1_456 g) ec4053_1551_1_409 ec4053_1551_1_328 (ec4053_1551_1_693 g (ec4053_1551_1_58 g) ec4053_1551_1_394 (nat_lit 100) (ec4053_1551_1_672 g ec4053_1551_1_85 (ec4053_1551_1_58 g) (ec4053_1551_1_568 g) (ec4053_1551_1_673 g))) (ec4053_1551_1_678 g ec4053_1551_1_14 (ec4053_1551_1_456 g) ec4053_1551_1_319 (ec4053_1551_1_833 g)) (ec4053_1551_1_402 g)))

theorem ec4053_1551_1_1043 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 6399)) ec4053_1551_1_785) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_785 Bool.false (nat_lit 6399) (ec4053_1551_1_1041 g)

theorem ec4053_1551_1_1044 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec4053_1551_1_207 (ec4053_1551_1_466 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2449424) ec4053_1551_1_133 (ec4053_1551_1_625 g) (Nat.add ec4053_1551_1_523 ec4053_1551_1_517) ec4053_1551_1_207 (ec4053_1551_1_466 g) (Nat.mul (nat_lit 146625) ec4053_1551_1_244) (Nat.mul (nat_lit 64) ec4053_1551_1_315) (ec4053_1551_1_689 g ec4053_1551_1_100 ec4053_1551_1_244 (nat_lit 146625) (ec4053_1551_1_678 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2449424)) (ec4053_1551_1_886 g))) (ec4053_1551_1_693 g (ec4053_1551_1_456 g) ec4053_1551_1_315 (nat_lit 64) (ec4053_1551_1_672 g ec4053_1551_1_14 (ec4053_1551_1_456 g) ec4053_1551_1_319 (ec4053_1551_1_833 g))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec4053_1551_1_1042 g)

theorem ec4053_1551_1_1045 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_280 g) (ec4053_1551_1_485 g)) (Nat.add ec4053_1551_1_620 ec4053_1551_1_633) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_979 g (ec4053_1551_1_971 g)

theorem ec4053_1551_1_1046 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_701 g) (Nat.add ec4053_1551_1_283 ec4053_1551_1_408) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_701 g) ec4053_1551_1_207 (ec4053_1551_1_466 g) ec4053_1551_1_283 ec4053_1551_1_408 (ec4053_1551_1_714 g ec4053_1551_1_100 ec4053_1551_1_227 (nat_lit 146625) (ec4053_1551_1_707 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 587012)) (ec4053_1551_1_889 g))) (ec4053_1551_1_713 g (ec4053_1551_1_456 g) ec4053_1551_1_363 (nat_lit 64) (ec4053_1551_1_703 g ec4053_1551_1_66 (ec4053_1551_1_456 g) (ec4053_1551_1_469 g) (ec4053_1551_1_704 g))) (ec4053_1551_1_1044 g)

theorem ec4053_1551_1_1047 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_374 g) ec4053_1551_1_462) (Nat.add ec4053_1551_1_675 ec4053_1551_1_576) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_933 g (ec4053_1551_1_374 g) ec4053_1551_1_462 ec4053_1551_1_675 ec4053_1551_1_576 (ec4053_1551_1_921 g ec4053_1551_1_464 (ec4053_1551_1_374 g) (ec4053_1551_1_907 g) (ec4053_1551_1_962 g)) (ec4053_1551_1_1011 g)

theorem ec4053_1551_1_1048 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_701 g) ec4053_1551_1_503 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_701 g) (Nat.add ec4053_1551_1_488 ec4053_1551_1_503) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_701 g) ec4053_1551_1_488 ec4053_1551_1_503 Bool.true Bool.false (ec4053_1551_1_1046 g)

theorem ec4053_1551_1_1049 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec4053_1551_1_456 g) (ec4053_1551_1_179 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_578 ec4053_1551_1_647) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1005 g (ec4053_1551_1_921 g ec4053_1551_1_445 (ec4053_1551_1_179 g) (ec4053_1551_1_895 g) (ec4053_1551_1_964 g))

theorem ec4053_1551_1_1050 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec4053_1551_1_571 (ec4053_1551_1_58 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_641 ec4053_1551_1_594) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_967 g (ec4053_1551_1_991 g)

theorem ec4053_1551_1_1051 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_578 ec4053_1551_1_647) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1049 g (ec4053_1551_1_954 g)

theorem ec4053_1551_1_1052 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_701 g) (Nat.add ec4053_1551_1_488 ec4053_1551_1_503) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1048 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_701 g) ec4053_1551_1_473 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_1551_1_701 g) (ec4053_1551_1_456 g) (ec4053_1551_1_179 g) ec4053_1551_1_370 ec4053_1551_1_347 (ec4053_1551_1_707 g ec4053_1551_1_66 (ec4053_1551_1_456 g) (ec4053_1551_1_469 g) (ec4053_1551_1_704 g)) (ec4053_1551_1_703 g ec4053_1551_1_21 (ec4053_1551_1_179 g) ec4053_1551_1_289 (ec4053_1551_1_841 g)) (ec4053_1551_1_954 g)))

theorem ec4053_1551_1_1053 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_641 ec4053_1551_1_594) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1050 g (ec4053_1551_1_951 g)

theorem ec4053_1551_1_1054 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec4053_1551_1_280 g) (ec4053_1551_1_58 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_617 ec4053_1551_1_594) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_978 g (ec4053_1551_1_991 g)

theorem ec4053_1551_1_1055 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 419430399)) ec4053_1551_1_779) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_779 Bool.false (nat_lit 419430399) (ec4053_1551_1_1051 g)

theorem ec4053_1551_1_1056 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec4053_1551_1_207 (ec4053_1551_1_276 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_221 (ec4053_1551_1_646 g) (Nat.add ec4053_1551_1_488 ec4053_1551_1_503) ec4053_1551_1_207 (ec4053_1551_1_276 g) ec4053_1551_1_307 (Nat.mul (nat_lit 64) ec4053_1551_1_325) (ec4053_1551_1_713 g ec4053_1551_1_100 ec4053_1551_1_243 (nat_lit 146625) (ec4053_1551_1_703 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 587012)) (ec4053_1551_1_889 g))) (ec4053_1551_1_714 g (ec4053_1551_1_179 g) ec4053_1551_1_325 (nat_lit 64) (ec4053_1551_1_707 g ec4053_1551_1_21 (ec4053_1551_1_179 g) ec4053_1551_1_289 (ec4053_1551_1_841 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec4053_1551_1_1052 g)

theorem ec4053_1551_1_1057 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 41523603199)) ec4053_1551_1_777) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_777 Bool.false (nat_lit 41523603199) (ec4053_1551_1_1053 g)

theorem ec4053_1551_1_1058 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_795 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_780 ec4053_1551_1_795) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_780 ec4053_1551_1_795 Bool.false Bool.true (ec4053_1551_1_1055 g)

theorem ec4053_1551_1_1059 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_786 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_781 ec4053_1551_1_786) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_781 ec4053_1551_1_786 Bool.false Bool.false (ec4053_1551_1_1057 g)

theorem ec4053_1551_1_1060 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_802 g) (Nat.add ec4053_1551_1_283 ec4053_1551_1_384) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_804 g ec4053_1551_1_207 (ec4053_1551_1_276 g) ec4053_1551_1_283 ec4053_1551_1_384 (ec4053_1551_1_803 g ec4053_1551_1_100 ec4053_1551_1_227 (nat_lit 146625) (ec4053_1551_1_800 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 587012)) (ec4053_1551_1_911 g))) (ec4053_1551_1_805 g (ec4053_1551_1_179 g) ec4053_1551_1_347 (nat_lit 64) (ec4053_1551_1_798 g ec4053_1551_1_21 (ec4053_1551_1_179 g) ec4053_1551_1_289 (ec4053_1551_1_900 g))) (ec4053_1551_1_1056 g)

theorem ec4053_1551_1_1061 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_802 g) ec4053_1551_1_499 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_802 g) (Nat.add ec4053_1551_1_478 ec4053_1551_1_499) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_802 g) ec4053_1551_1_478 ec4053_1551_1_499 Bool.true Bool.true (ec4053_1551_1_1060 g)

theorem ec4053_1551_1_1062 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_815 ec4053_1551_1_793) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_815 ec4053_1551_1_793 Bool.false Bool.false (ec4053_1551_1_934 g ec4053_1551_1_811 Bool.false (nat_lit 41523603199) (ec4053_1551_1_931 g ec4053_1551_1_117 ec4053_1551_1_52 ec4053_1551_1_728 ec4053_1551_1_716 (ec4053_1551_1_928 g ec4053_1551_1_59 ec4053_1551_1_722 (nat_lit 10) (ec4053_1551_1_922 g ec4053_1551_1_530 ec4053_1551_1_59 (ec4053_1551_1_919 g) (ec4053_1551_1_923 g))) (ec4053_1551_1_921 g ec4053_1551_1_509 ec4053_1551_1_52 (ec4053_1551_1_916 g) (ec4053_1551_1_957 g)) ec4053_1551_1_206)) (ec4053_1551_1_1033 g)

theorem ec4053_1551_1_1063 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_590 g) ec4053_1551_1_462) (Nat.add ec4053_1551_1_613 ec4053_1551_1_576) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_988 g (ec4053_1551_1_1011 g)

theorem ec4053_1551_1_1064 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec4053_1551_1_456 g) (ec4053_1551_1_102 g) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_600 ec4053_1551_1_580) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1004 g (ec4053_1551_1_997 g)

theorem ec4053_1551_1_1065 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_600 ec4053_1551_1_580) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1064 g (ec4053_1551_1_402 g)

theorem ec4053_1551_1_1066 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec4053_1551_1_924 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_470 g) ec4053_1551_1_190) (Nat.add ec4053_1551_1_601 ec4053_1551_1_555) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_994 g (ec4053_1551_1_1019 g)

theorem ec4053_1551_1_1067 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 419430399)) ec4053_1551_1_760) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_760 Bool.false (nat_lit 419430399) (ec4053_1551_1_1065 g)

theorem ec4053_1551_1_1068 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_797 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_762 ec4053_1551_1_797) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_762 ec4053_1551_1_797 Bool.false Bool.false (ec4053_1551_1_1067 g)

theorem ec4053_1551_1_1069 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT ec4053_1551_1_168 ec4053_1551_1_468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_561 ec4053_1551_1_577) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1026 g (ec4053_1551_1_1010 g)

theorem ec4053_1551_1_1070 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_561 ec4053_1551_1_577) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1069 g OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec4053_1551_1_1071 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 13782939506)) ec4053_1551_1_753) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_753 Bool.true (nat_lit 13782939506) (ec4053_1551_1_1070 g)

theorem ec4053_1551_1_1072 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_586 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_755 ec4053_1551_1_586) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_755 ec4053_1551_1_586 Bool.true Bool.true (ec4053_1551_1_1071 g)

theorem ec4053_1551_1_1073 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @Eq.{1} Real (ec4053_1551_1_590 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_280 g) (ec4053_1551_1_485 g)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_612 ec4053_1551_1_783) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_989 g (ec4053_1551_1_1045 g)

theorem ec4053_1551_1_1074 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec4053_1551_1_470 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_374 g) ec4053_1551_1_462) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_599 ec4053_1551_1_782) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_995 g (ec4053_1551_1_1047 g)

theorem ec4053_1551_1_1075 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec4053_1551_1_749 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_590 g) ec4053_1551_1_462) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_654 ec4053_1551_1_761) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_929 g (ec4053_1551_1_749 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_590 g) ec4053_1551_1_462) ec4053_1551_1_654 ec4053_1551_1_761 (ec4053_1551_1_922 g ec4053_1551_1_452 (ec4053_1551_1_749 g) (ec4053_1551_1_898 g) (ec4053_1551_1_963 g)) (ec4053_1551_1_1063 g)

theorem ec4053_1551_1_1076 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_872 ec4053_1551_1_787) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1025 g (ec4053_1551_1_1039 g)

theorem ec4053_1551_1_1077 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_885 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_896 ec4053_1551_1_885) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_896 ec4053_1551_1_885 Bool.false Bool.false (ec4053_1551_1_1076 g)

theorem ec4053_1551_1_1078 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4053_1551_1_485 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_470 g) ec4053_1551_1_190) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_640 ec4053_1551_1_756) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_977 g (ec4053_1551_1_1066 g)

theorem ec4053_1551_1_1079 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_599 ec4053_1551_1_782) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1074 g (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec4053_1551_1_457 g) (ec4053_1551_1_290 g) (ec4053_1551_1_953 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec4053_1551_1_164 (ec4053_1551_1_661 g) (Nat.add ec4053_1551_1_549 ec4053_1551_1_450) (ec4053_1551_1_457 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec4053_1551_1_290 g)) ec4053_1551_1_371 (Nat.mul (nat_lit 2) ec4053_1551_1_300) (ec4053_1551_1_724 g ec4053_1551_1_98 (ec4053_1551_1_457 g) (ec4053_1551_1_496 g) (ec4053_1551_1_727 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_723 g) (ec4053_1551_1_290 g) ec4053_1551_1_300 (nat_lit 2) (ec4053_1551_1_719 g ec4053_1551_1_11 (ec4053_1551_1_290 g) ec4053_1551_1_308 (ec4053_1551_1_870 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_723 g) ec4053_1551_1_549 ec4053_1551_1_450 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_723 g) (ec4053_1551_1_457 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4053_1551_1_290 g) ec4053_1551_1_100) ec4053_1551_1_385 ec4053_1551_1_451 (ec4053_1551_1_719 g ec4053_1551_1_98 (ec4053_1551_1_457 g) (ec4053_1551_1_496 g) (ec4053_1551_1_727 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec4053_1551_1_723 g) (ec4053_1551_1_290 g) ec4053_1551_1_100 ec4053_1551_1_342 ec4053_1551_1_248 (ec4053_1551_1_891 g) (ec4053_1551_1_724 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4053_1551_1_892 g))) (ec4053_1551_1_26 g).2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_1551_1_723 g) ec4053_1551_1_100 (ec4053_1551_1_290 g) ec4053_1551_1_216 ec4053_1551_1_342 (ec4053_1551_1_719 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec4053_1551_1_892 g)) (ec4053_1551_1_891 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40000000004) ec4053_1551_1_95 (ec4053_1551_1_490 g) (Nat.add ec4053_1551_1_444 ec4053_1551_1_354) ec4053_1551_1_100 (ec4053_1551_1_290 g) ec4053_1551_1_162 ec4053_1551_1_232 (ec4053_1551_1_817 g) (ec4053_1551_1_543 g ec4053_1551_1_6 (ec4053_1551_1_290 g) ec4053_1551_1_326 (ec4053_1551_1_541 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec4053_1551_1_538 g) ec4053_1551_1_444 ec4053_1551_1_354 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec4053_1551_1_538 g) ec4053_1551_1_208 (ec4053_1551_1_290 g) ec4053_1551_1_234 ec4053_1551_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec4053_1551_1_538 g) ec4053_1551_1_100 ec4053_1551_1_141 (nat_lit 10000000000) (ec4053_1551_1_543 g (nat_lit 1) ec4053_1551_1_100 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (ec4053_1551_1_778 g))) (ec4053_1551_1_537 g ec4053_1551_1_6 (ec4053_1551_1_290 g) ec4053_1551_1_326 (ec4053_1551_1_541 g)) (ec4053_1551_1_260 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R g) (ec4053_1551_1_290 g) (ec4053_1551_1_839 g) (ec4053_1551_1_231 g).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec4053_1551_1_538 g) ec4053_1551_1_218 Bool.true (nat_lit 9999999998) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec4053_1551_1_538 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4053_1551_1_100 (nat_lit 0) ec4053_1551_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec4053_1551_1_538 g)) (ec4053_1551_1_817 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

theorem ec4053_1551_1_1080 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 6399)) ec4053_1551_1_818) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_818 Bool.true (nat_lit 6399) (ec4053_1551_1_1079 g)

theorem ec4053_1551_1_1081 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_640 ec4053_1551_1_756) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1078 g ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec4053_1551_1_470 g)).2.1 (ec4053_1551_1_956 g))

theorem ec4053_1551_1_1082 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.mul (Nat.succ (nat_lit 6399)) ec4053_1551_1_812) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_934 g ec4053_1551_1_812 Bool.true (nat_lit 6399) (ec4053_1551_1_1081 g)

theorem ec4053_1551_1_1083 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_823 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_816 ec4053_1551_1_823) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_816 ec4053_1551_1_823 Bool.true Bool.false (ec4053_1551_1_1082 g)

theorem ec4053_1551_1_1084 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_762 ec4053_1551_1_797) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1068 g (ec4053_1551_1_1022 g)

theorem ec4053_1551_1_1085 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_781 ec4053_1551_1_786) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1059 g (ec4053_1551_1_1043 g)

theorem ec4053_1551_1_1086 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_880 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_878 ec4053_1551_1_880) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_878 ec4053_1551_1_880 Bool.false Bool.true (ec4053_1551_1_1085 g)

theorem ec4053_1551_1_1087 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_755 ec4053_1551_1_586) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1072 g (ec4053_1551_1_1028 g)

theorem ec4053_1551_1_1088 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_879 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_808 ec4053_1551_1_879) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_808 ec4053_1551_1_879 Bool.true Bool.false (ec4053_1551_1_1087 g)

theorem ec4053_1551_1_1089 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_896 ec4053_1551_1_885) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1077 g (ec4053_1551_1_1062 g)

theorem ec4053_1551_1_1090 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_808 ec4053_1551_1_879) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1088 g (ec4053_1551_1_1084 g)

theorem ec4053_1551_1_1091 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_918 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_899 ec4053_1551_1_918) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_899 ec4053_1551_1_918 Bool.true Bool.false (ec4053_1551_1_1090 g)

theorem ec4053_1551_1_1092 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_899 ec4053_1551_1_918) (Bool.or Bool.true Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_1091 g (ec4053_1551_1_1089 g)

theorem ec4053_1551_1_1093 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) ec4053_1551_1_945 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec4053_1551_1_924 g) (Nat.add ec4053_1551_1_941 ec4053_1551_1_945) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec4053_1551_1_930 g ec4053_1551_1_941 ec4053_1551_1_945 Bool.true Bool.true (ec4053_1551_1_1092 g)

theorem ec4053_1551_1_1094 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g)) → @LT.lt.{0} Real Real.instLT (ec4053_1551_1_115 g) (ec4053_1551_1_734 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec4053_1551_1_734 g) (ec4053_1551_1_115 g) h

theorem ec4053_1551_1_1095 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_115 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4053_1551_1_734 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec4053_1551_1_115 g) (ec4053_1551_1_734 g) (ec4053_1551_1_1094 g h) (ec4053_1551_1_955 g)

theorem ec4053_1551_1_1096 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_734 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (h : Not (@LE.le.{0} Real Real.instLE (ec4053_1551_1_734 g) (ec4053_1551_1_115 g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec4053_1551_1_115 g) (ec4053_1551_1_734 g) (ec4053_1551_1_53 g).1 (ec4053_1551_1_1094 g h)

theorem ec4053_1551_1_1123 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LT.lt.{0} Nat (@Preorder.toLT.{0} Nat Nat.instPreorder) ec4053_1551_1_74 T :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @ec4053_1551_1_615 g T (ec4053_1551_1_959 g) hT

theorem ec4053_1551_1_1173 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {c d : Int}, @Eq.{1} Int (ec4053_1551_1_37 T) (ec4053_1551_1_1164 g T) → @Eq.{1} Int c d → @Eq.{1} Int (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (ec4053_1551_1_37 T) c) (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (ec4053_1551_1_1164 g T) d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Lean.Omega.Int.sub_congr (ec4053_1551_1_37 T) (ec4053_1551_1_1164 g T)

theorem ec4053_1551_1_1176 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Int (ec4053_1551_1_1113 g T) (ec4053_1551_1_1174 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Eq.symm.{1} Int (ec4053_1551_1_1174 g T) (ec4053_1551_1_1113 g T) (@Lean.Omega.LinearCombo.coordinate_eval_6 (ec4053_1551_1_406 g) (ec4053_1551_1_605 g) (ec4053_1551_1_37 T) (ec4053_1551_1_1147 g T) (ec4053_1551_1_1153 g T) (ec4053_1551_1_1112 g T) (ec4053_1551_1_1113 g T) (@List.nil.{0} Int))

theorem ec4053_1551_1_1177 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Int (ec4053_1551_1_37 T) (ec4053_1551_1_1164 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Eq.symm.{1} Int (ec4053_1551_1_1164 g T) (ec4053_1551_1_37 T) (@Lean.Omega.LinearCombo.coordinate_eval_2 (ec4053_1551_1_406 g) (ec4053_1551_1_605 g) (ec4053_1551_1_37 T) (ec4053_1551_1_1155 g T))

theorem ec4053_1551_1_1178 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Int (ec4053_1551_1_1112 g T) (ec4053_1551_1_1175 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @Eq.symm.{1} Int (ec4053_1551_1_1175 g T) (ec4053_1551_1_1112 g T) (@Lean.Omega.LinearCombo.coordinate_eval_5 (ec4053_1551_1_406 g) (ec4053_1551_1_605 g) (ec4053_1551_1_37 T) (ec4053_1551_1_1147 g T) (ec4053_1551_1_1153 g T) (ec4053_1551_1_1112 g T) (ec4053_1551_1_1126 g T))

theorem ec4053_1551_1_1180 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Int (ec4053_1551_1_1112 g T) (ec4053_1551_1_1175 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1178 g T

theorem ec4053_1551_1_1185 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) {c d : Int}, @Eq.{1} Int (ec4053_1551_1_37 T) (ec4053_1551_1_1164 g T) → @Eq.{1} Int c d → @Eq.{1} Int (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (ec4053_1551_1_37 T) c) (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (ec4053_1551_1_1164 g T) d) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @ec4053_1551_1_1173 g T

theorem ec4053_1551_1_1204 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Int (ec4053_1551_1_1113 g T) (ec4053_1551_1_1174 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1176 g T

theorem ec4053_1551_1_1210 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @Eq.{1} Int (ec4053_1551_1_37 T) (ec4053_1551_1_1164 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec4053_1551_1_1177 g T

theorem ec4053_1551_1_1214 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), Not (@LE.le.{0} Nat instLENat (ec4053_1551_1_1117 g T) T) → @Eq.{1} Bool (Lean.Omega.Constraint.sat' (Lean.Omega.tidyConstraint ec4053_1551_1_269 ec4053_1551_1_650) (Lean.Omega.tidyCoeffs ec4053_1551_1_269 ec4053_1551_1_650) (ec4053_1551_1_1186 g T)) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Not (@LE.le.{0} Nat instLENat (ec4053_1551_1_1117 g T) T)) ↦ @ec4053_1551_1_285 ec4053_1551_1_650 (ec4053_1551_1_1186 g T) (@ec4053_1551_1_123 ec4053_1551_1_650 (ec4053_1551_1_1186 g T) (@ec4053_1551_1_149 (ec4053_1551_1_1203 g T) (ec4053_1551_1_1188 g T) Int.instLEInt (@Int.sub_nonneg_of_le (ec4053_1551_1_1209 g T) (ec4053_1551_1_1116 T) (@Int.add_one_le_of_lt (ec4053_1551_1_37 T) (ec4053_1551_1_1209 g T) (@Lean.Omega.Int.ofNat_lt_of_lt T (ec4053_1551_1_1207 g T) (@Nat.lt_of_not_le (ec4053_1551_1_1207 g T) T a)))) (@Eq.trans.{1} Int (ec4053_1551_1_1203 g T) (ec4053_1551_1_157 (ec4053_1551_1_1182 g T) (ec4053_1551_1_1191 g T)) (ec4053_1551_1_1188 g T) (@Lean.Omega.Int.sub_congr (ec4053_1551_1_1209 g T) (ec4053_1551_1_1182 g T) (ec4053_1551_1_1116 T) (ec4053_1551_1_1191 g T) (@Eq.trans.{1} Int (ec4053_1551_1_1209 g T) (ec4053_1551_1_1184 g T) (ec4053_1551_1_1182 g T) (Int.natCast_add (ec4053_1551_1_1200 g T) ec4053_1551_1_94) (@Eq.trans.{1} Int (ec4053_1551_1_1184 g T) (ec4053_1551_1_137 (ec4053_1551_1_1213 g T) (ec4053_1551_1_1198 g T)) (ec4053_1551_1_1182 g T) (@Lean.Omega.Int.add_congr (ec4053_1551_1_1208 g T) (ec4053_1551_1_1213 g T) ec4053_1551_1_184 (ec4053_1551_1_1198 g T) (ec4053_1551_1_1204 g T) ((by (try delta Lean.Omega.LinearCombo.eval instOfNat Lean.Omega.Coeffs.ofList Nat.ceil Real.semiring Real.partialOrder FloorRing.toFloorSemiring Real.instRing Real.linearOrder Real.instFloorRing OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R HMul.hMul instHMul Int.instMul Fintype.card Bool.fintype HPow.hPow instHPow NPow.toPow Monoid.toNPow Nat.instMonoid OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin instMulNat OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row Sigma.instFintype OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate.match_1); exact (@Eq.refl.{1} Int ec4053_1551_1_184)))) (@Eq.symm.{1} Int (ec4053_1551_1_1182 g T) (ec4053_1551_1_137 (ec4053_1551_1_1192 g T) (ec4053_1551_1_1198 g T)) (Lean.Omega.LinearCombo.add_eval ec4053_1551_1_667 ec4053_1551_1_209 (ec4053_1551_1_1186 g T))))) (@Eq.trans.{1} Int (ec4053_1551_1_1116 T) (ec4053_1551_1_137 (ec4053_1551_1_1190 g T) (ec4053_1551_1_1198 g T)) (ec4053_1551_1_1191 g T) (@Lean.Omega.Int.add_congr (ec4053_1551_1_37 T) (ec4053_1551_1_1190 g T) ec4053_1551_1_83 (ec4053_1551_1_1198 g T) (ec4053_1551_1_1210 g T) ((by (try delta Lean.Omega.LinearCombo.eval Lean.Omega.Coeffs.ofList Nat.cast instNatCastInt Nat.ceil Real.semiring Real.partialOrder FloorRing.toFloorSemiring Real.instRing Real.linearOrder Real.instFloorRing OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R HMul.hMul instHMul Int.instMul Fintype.card Bool.fintype HPow.hPow instHPow NPow.toPow Monoid.toNPow Nat.instMonoid OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin instMulNat OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row Sigma.instFintype OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate.match_1); exact (@Eq.refl.{1} Int ec4053_1551_1_83)))) (@Eq.symm.{1} Int (ec4053_1551_1_1191 g T) (ec4053_1551_1_137 (ec4053_1551_1_1159 g T) (ec4053_1551_1_1198 g T)) (Lean.Omega.LinearCombo.add_eval ec4053_1551_1_513 ec4053_1551_1_209 (ec4053_1551_1_1186 g T))))) (@Eq.symm.{1} Int (ec4053_1551_1_1188 g T) (ec4053_1551_1_157 (Lean.Omega.LinearCombo.eval ec4053_1551_1_681 (ec4053_1551_1_1186 g T)) (Lean.Omega.LinearCombo.eval ec4053_1551_1_516 (ec4053_1551_1_1186 g T))) (Lean.Omega.LinearCombo.sub_eval ec4053_1551_1_681 ec4053_1551_1_516 (ec4053_1551_1_1186 g T))))))

theorem ec4053_1551_1_1215 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → Not (@LE.le.{0} Nat instLENat (ec4053_1551_1_1117 g T) T) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) (a : Not (@LE.le.{0} Nat instLENat (ec4053_1551_1_1117 g T) T)) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible ec4053_1551_1_414 (@of_decide_eq_true (@Eq.{1} Bool ec4053_1551_1_428 Bool.true) ec4053_1551_1_439 ((by (try delta Decidable.decide Lean.Omega.Constraint.isImpossible OfNat.ofNat instOfNat instDecidableEqBool Lean.Omega.Constraint.isImpossible.match_1); exact (@Eq.refl.{1} Bool Bool.true)))) ec4053_1551_1_642 (ec4053_1551_1_1186 g T) (@Lean.Omega.Constraint.combine_sat' ec4053_1551_1_268 ec4053_1551_1_273 ec4053_1551_1_642 (ec4053_1551_1_1186 g T) (@ec4053_1551_1_285 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (@List.cons.{0} Int (ec4053_1551_1_27 (@OfNat.ofNat.{0} Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@List.nil.{0} Int)))))))) (ec4053_1551_1_1186 g T) (ec4053_1551_1_454 ec4053_1551_1_93 ec4053_1551_1_651 ec4053_1551_1_188 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_146 ec4053_1551_1_350)))))) (ec4053_1551_1_1186 g T) (@ec4053_1551_1_123 ec4053_1551_1_651 (ec4053_1551_1_1186 g T) (@ec4053_1551_1_149 (ec4053_1551_1_1194 g T) (ec4053_1551_1_1199 g T) Int.instLEInt (@Int.sub_nonneg_of_le (ec4053_1551_1_1181 g T) (ec4053_1551_1_1208 g T) (@Lean.Omega.Int.ofNat_le_of_le (ec4053_1551_1_1200 g T) (ec4053_1551_1_1202 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow_le g T))) (@Eq.trans.{1} Int (ec4053_1551_1_1194 g T) (ec4053_1551_1_157 (ec4053_1551_1_1183 g T) (ec4053_1551_1_1213 g T)) (ec4053_1551_1_1199 g T) (@Lean.Omega.Int.sub_congr (ec4053_1551_1_1181 g T) (ec4053_1551_1_1183 g T) (ec4053_1551_1_1208 g T) (ec4053_1551_1_1213 g T) (ec4053_1551_1_1180 g T) (ec4053_1551_1_1204 g T)) (@Eq.symm.{1} Int (ec4053_1551_1_1199 g T) (ec4053_1551_1_157 (ec4053_1551_1_1187 g T) (ec4053_1551_1_1192 g T)) (Lean.Omega.LinearCombo.sub_eval ec4053_1551_1_636 ec4053_1551_1_667 (ec4053_1551_1_1186 g T)))))) (@ec4053_1551_1_285 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_144 (ec4053_1551_1_272 ec4053_1551_1_239)))))) (ec4053_1551_1_1186 g T) (ec4053_1551_1_454 ec4053_1551_1_83 ec4053_1551_1_616 ec4053_1551_1_188 ec4053_1551_1_652 (ec4053_1551_1_1186 g T) (@ec4053_1551_1_123 ec4053_1551_1_616 (ec4053_1551_1_1186 g T) (@ec4053_1551_1_149 (ec4053_1551_1_1201 g T) (ec4053_1551_1_1197 g T) Int.instLEInt (@ec4053_1551_1_1107 T (ec4053_1551_1_1206 g T) (@Lean.Omega.Int.ofNat_le_of_le (ec4053_1551_1_1118 g T) T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.three_depth_le g T))) (@Eq.trans.{1} Int (ec4053_1551_1_1201 g T) (ec4053_1551_1_1205 g T (ec4053_1551_1_1212 g T)) (ec4053_1551_1_1197 g T) (@ec4053_1551_1_1185 g T (ec4053_1551_1_1206 g T) (ec4053_1551_1_1212 g T) (ec4053_1551_1_1210 g T) (@Eq.trans.{1} Int (ec4053_1551_1_1206 g T) (ec4053_1551_1_1196 g T) (ec4053_1551_1_1212 g T) (Int.natCast_mul ec4053_1551_1_70 (ec4053_1551_1_1202 g T)) (@Eq.trans.{1} Int (ec4053_1551_1_1196 g T) (ec4053_1551_1_1189 g T (ec4053_1551_1_1183 g T)) (ec4053_1551_1_1212 g T) (@Lean.Omega.Int.mul_congr ec4053_1551_1_191 (ec4053_1551_1_1211 g T) (ec4053_1551_1_1181 g T) (ec4053_1551_1_1183 g T) ((by (try delta Lean.Omega.LinearCombo.eval instOfNat Lean.Omega.Coeffs.ofList Nat.ceil Real.semiring Real.partialOrder FloorRing.toFloorSemiring Real.instRing Real.linearOrder Real.instFloorRing OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R HMul.hMul instHMul Int.instMul Fintype.card Bool.fintype HPow.hPow instHPow NPow.toPow Monoid.toNPow Nat.instMonoid OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin instMulNat OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row Sigma.instFintype OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate.match_1); exact (@Eq.refl.{1} Int ec4053_1551_1_191))) (ec4053_1551_1_1180 g T)) (@Eq.symm.{1} Int (ec4053_1551_1_1212 g T) (ec4053_1551_1_1189 g T (ec4053_1551_1_1187 g T)) (Lean.Omega.LinearCombo.mul_eval ec4053_1551_1_181 ec4053_1551_1_636 (ec4053_1551_1_1186 g T) (@of_decide_eq_true (Or (Lean.Omega.Coeffs.isZero (@List.nil.{0} Int)) (Lean.Omega.Coeffs.isZero ec4053_1551_1_607)) ec4053_1551_1_813 ((by (try delta Decidable.decide Lean.Omega.Coeffs.isZero OfNat.ofNat instOfNat instDecidableOr List.decidableBAll Int.instDecidableEq instDecidableAnd.match_1); exact (@Eq.refl.{1} Bool Bool.true))))))))) (@Eq.symm.{1} Int (ec4053_1551_1_1197 g T) (ec4053_1551_1_1195 g T (Lean.Omega.LinearCombo.eval ec4053_1551_1_639 (ec4053_1551_1_1186 g T))) (ec4053_1551_1_520 ec4053_1551_1_639 (ec4053_1551_1_1186 g T)))))) (ec4053_1551_1_1214 g T a))))) (Lean.Omega.combo_sat' ec4053_1551_1_273 ec4053_1551_1_268 ec4053_1551_1_83 ec4053_1551_1_459 ec4053_1551_1_188 ec4053_1551_1_652 (ec4053_1551_1_1186 g T) (@Lean.Omega.Constraint.addInequality_sat ec4053_1551_1_188 ec4053_1551_1_459 (ec4053_1551_1_1186 g T) (@ec4053_1551_1_149 (ec4053_1551_1_1114 T) (ec4053_1551_1_1193 g T) Int.instLEInt (@ec4053_1551_1_1107 T ec4053_1551_1_448 (@Int.add_one_le_of_lt ec4053_1551_1_170 (ec4053_1551_1_37 T) (@Lean.Omega.Int.ofNat_lt_of_lt ec4053_1551_1_74 T (ec4053_1551_1_1123 g T hT)))) (@Eq.trans.{1} Int (ec4053_1551_1_1114 T) (ec4053_1551_1_1205 g T (ec4053_1551_1_1198 g T)) (ec4053_1551_1_1193 g T) (@ec4053_1551_1_1185 g T ec4053_1551_1_448 (ec4053_1551_1_1198 g T) (ec4053_1551_1_1210 g T) ((by (try delta Lean.Omega.LinearCombo.eval Lean.Omega.Coeffs.ofList Nat.ceil Real.semiring Real.partialOrder FloorRing.toFloorSemiring Real.instRing Real.linearOrder Real.instFloorRing OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.R HMul.hMul instHMul Int.instMul Fintype.card Bool.fintype HPow.hPow instHPow NPow.toPow Monoid.toNPow Nat.instMonoid OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin instMulNat OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Col OAI.NumberTheory.Transcendence.PolyAction.Mon.instFintypeOfFinite OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Row Sigma.instFintype OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate.match_1); exact (@Eq.refl.{1} Int ec4053_1551_1_448)))) (@Eq.symm.{1} Int (ec4053_1551_1_1193 g T) (ec4053_1551_1_1195 g T (ec4053_1551_1_1198 g T)) (ec4053_1551_1_520 ec4053_1551_1_209 (ec4053_1551_1_1186 g T)))))) (ec4053_1551_1_1214 g T a)))

theorem ec4053_1551_1_1216 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LE.le.{0} Nat instLENat (ec4053_1551_1_1117 g T) T :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @Decidable.byContradiction (@LE.le.{0} Nat instLENat (ec4053_1551_1_1117 g T) T) (Nat.decLe (ec4053_1551_1_1117 g T) T) (ec4053_1551_1_1215 g T hT)

theorem ec4053_1551_1_1217 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → ∀ (i : Nat), @LE.le.{0} Nat instLENat (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat)) (ec4053_1551_1_1117 g T) i) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat)) T i) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @Nat.pow_le_pow_left (ec4053_1551_1_1117 g T) T (ec4053_1551_1_1216 g T hT)

theorem ec4053_1551_1_1218 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LE.le.{0} Nat instLENat (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat)) (ec4053_1551_1_1117 g T) (ec4053_1551_1_78 g)) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat)) T (ec4053_1551_1_78 g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ ec4053_1551_1_1217 g T hT (ec4053_1551_1_78 g)

theorem ec4053_1551_1_1219 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (@Fintype.card.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1109 g T)) (ec4053_1551_1_1125 g T)) (ec4053_1551_1_1115 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @ec4053_1551_1_36 (@Fintype.card.{0} (OAI.NumberTheory.Transcendence.PolyAction.Mon.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (ec4053_1551_1_1109 g T)) (ec4053_1551_1_1125 g T)) (ec4053_1551_1_357 (ec4053_1551_1_1117 g T) (ec4053_1551_1_78 g)) (ec4053_1551_1_1115 g T) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.card_le.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.fin g) (ec4053_1551_1_1109 g T)) (ec4053_1551_1_1218 g T hT)

theorem ec4053_1551_1_1220 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T → @LE.le.{0} Nat instLENat (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) (ec4053_1551_1_569 g) (ec4053_1551_1_1129 g T)) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) T (ec4053_1551_1_1115 g T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) (ec4053_1551_1_569 g) T) ↦ @Nat.mul_le_mul (ec4053_1551_1_569 g) (ec4053_1551_1_1129 g T) T (ec4053_1551_1_1115 g T) hT (ec4053_1551_1_1219 g T hT)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end


