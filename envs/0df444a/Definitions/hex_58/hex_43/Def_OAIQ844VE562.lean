-- Prove2me | Definitions.hex_58.hex_43.Def_OAIQ844VE562
-- name    : OAIQ844VE562
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:08:30.204671+00:00
-- url     : https://prove2.me/theorems/58438df4-ec03-503f-a8f1-f8ca4e72793d
-- title:
--   Definitions bundle OAIQ844VE562 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 552 declarations of OpenAI's Lean: 247 definitions and 305 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_161` and 207 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE539`, `OAIQ844VE553` and `OAIQ844VE554` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE567`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_b2.hex_da.Def_OAIQ844VE539
import Definitions.hex_9b.hex_45.Def_OAIQ844VE553
import Definitions.hex_b4.hex_aa.Def_OAIQ844VE554

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

attribute [local instance] s_ne_zero

theorem ec82752_2503_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P) ec82752_2503_1_41 (ec82752_2503_1_253 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_439 P ec82752_2503_1_41 (ec82752_2503_1_257 P) (ec82752_2503_1_253 P) (ec82752_2503_1_436 P)

theorem ec82752_2503_1_503 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 ec82752_2503_1_406 ec82752_2503_1_43 ec82752_2503_1_370 :=
  ec82752_2503_1_452 ec82752_2503_1_43 ec82752_2503_1_31 ec82752_2503_1_370 ec82752_2503_1_453

theorem ec82752_2503_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P) ec82752_2503_1_25 ec82752_2503_1_153 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_439 P ec82752_2503_1_25 (ec82752_2503_1_52 P) ec82752_2503_1_153 (ec82752_2503_1_501 P)

theorem ec82752_2503_1_516 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec82752_2503_1_82 ec82752_2503_1_406 ec82752_2503_1_0 ec82752_2503_1_143 :=
  ec82752_2503_1_452 ec82752_2503_1_0 ec82752_2503_1_288 ec82752_2503_1_143 ec82752_2503_1_503

theorem ec82752_2503_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_451 (Nat.add ec82752_2503_1_151 ec82752_2503_1_222) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_2503_1_451 ec82752_2503_1_101 ec82752_2503_1_68 ec82752_2503_1_151 ec82752_2503_1_222 (ec82752_2503_1_456 ec82752_2503_1_62 ec82752_2503_1_117 (nat_lit 3519) (ec82752_2503_1_448 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec82752_2503_1_516)) (ec82752_2503_1_457 ec82752_2503_1_31 ec82752_2503_1_187 (nat_lit 256) (ec82752_2503_1_450 ec82752_2503_1_43 ec82752_2503_1_31 ec82752_2503_1_370 ec82752_2503_1_453)) ec82752_2503_1_559

theorem ec82752_2503_1_566 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_451 ec82752_2503_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_451 (Nat.add ec82752_2503_1_287 ec82752_2503_1_292) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec82752_2503_1_451 ec82752_2503_1_287 ec82752_2503_1_292 Bool.true Bool.false ec82752_2503_1_565

theorem ec82752_2503_1_567 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec82752_2503_1_451 (Nat.add ec82752_2503_1_287 ec82752_2503_1_292) (Bool.or Bool.true Bool.false) :=
  ec82752_2503_1_566 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec82752_2503_1_451 ec82752_2503_1_278 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec82752_2503_1_451 ec82752_2503_1_31 ec82752_2503_1_288 ec82752_2503_1_182 ec82752_2503_1_168 (ec82752_2503_1_448 ec82752_2503_1_43 ec82752_2503_1_31 ec82752_2503_1_370 ec82752_2503_1_453) (ec82752_2503_1_450 ec82752_2503_1_0 ec82752_2503_1_288 ec82752_2503_1_143 ec82752_2503_1_503) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec82752_2503_1_272 Bool.false (nat_lit 1000000) (nat_lit 1) ec82752_2503_1_266)))

theorem ec82752_2503_1_568 :
    @LT.lt.{0} Real Real.instLT ec82752_2503_1_101 ec82752_2503_1_297 :=
  ec82752_2503_1_114 ec82752_2503_1_406 (Nat.add ec82752_2503_1_287 ec82752_2503_1_292) ec82752_2503_1_101 ec82752_2503_1_297 ec82752_2503_1_154 (Nat.mul (nat_lit 256) ec82752_2503_1_171) (ec82752_2503_1_457 ec82752_2503_1_62 ec82752_2503_1_112 (nat_lit 3519) (ec82752_2503_1_450 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec82752_2503_1_516)) (ec82752_2503_1_456 ec82752_2503_1_288 ec82752_2503_1_171 (nat_lit 256) (ec82752_2503_1_448 ec82752_2503_1_0 ec82752_2503_1_288 ec82752_2503_1_143 ec82752_2503_1_503)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec82752_2503_1_567

theorem ec82752_2503_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_460 P) (Nat.add ec82752_2503_1_151 ec82752_2503_1_184) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_2503_1_460 P) ec82752_2503_1_101 ec82752_2503_1_297 ec82752_2503_1_151 ec82752_2503_1_184 (ec82752_2503_1_466 P ec82752_2503_1_62 ec82752_2503_1_117 (nat_lit 3519) (ec82752_2503_1_459 P (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_2503_1_518 P))) (ec82752_2503_1_465 P ec82752_2503_1_288 ec82752_2503_1_168 (nat_lit 256) (ec82752_2503_1_462 P ec82752_2503_1_0 ec82752_2503_1_288 ec82752_2503_1_143 (ec82752_2503_1_507 P))) ec82752_2503_1_568

theorem ec82752_2503_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_460 P) ec82752_2503_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_460 P) (Nat.add ec82752_2503_1_274 ec82752_2503_1_291) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_2503_1_460 P) ec82752_2503_1_274 ec82752_2503_1_291 Bool.true Bool.false (ec82752_2503_1_569 P)

theorem ec82752_2503_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_460 P) (Nat.add ec82752_2503_1_274 ec82752_2503_1_291) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_570 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_2503_1_460 P) ec82752_2503_1_279 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_2503_1_460 P) ec82752_2503_1_288 (ec82752_2503_1_72 P) ec82752_2503_1_171 ec82752_2503_1_187 (ec82752_2503_1_459 P ec82752_2503_1_0 ec82752_2503_1_288 ec82752_2503_1_143 (ec82752_2503_1_507 P)) (ec82752_2503_1_462 P ec82752_2503_1_43 (ec82752_2503_1_72 P) ec82752_2503_1_370 (ec82752_2503_1_463 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec82752_2503_1_272 (ec82752_2503_1_42 P) (ec82752_2503_1_290 P) ec82752_2503_1_541)))

theorem ec82752_2503_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_2503_1_101 (ec82752_2503_1_109 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_114 (ec82752_2503_1_420 P) (Nat.add ec82752_2503_1_274 ec82752_2503_1_291) ec82752_2503_1_101 (ec82752_2503_1_109 P) ec82752_2503_1_154 (Nat.mul (nat_lit 256) ec82752_2503_1_182) (ec82752_2503_1_465 P ec82752_2503_1_62 ec82752_2503_1_112 (nat_lit 3519) (ec82752_2503_1_462 P (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_2503_1_518 P))) (ec82752_2503_1_466 P (ec82752_2503_1_72 P) ec82752_2503_1_182 (nat_lit 256) (ec82752_2503_1_459 P ec82752_2503_1_43 (ec82752_2503_1_72 P) ec82752_2503_1_370 (ec82752_2503_1_463 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec82752_2503_1_571 P)

theorem ec82752_2503_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_381 P) (Nat.add ec82752_2503_1_208 ec82752_2503_1_222) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_2503_1_381 P) ec82752_2503_1_101 (ec82752_2503_1_109 P) ec82752_2503_1_208 ec82752_2503_1_222 (ec82752_2503_1_385 P ec82752_2503_1_62 ec82752_2503_1_171 (nat_lit 3519) (ec82752_2503_1_380 P ec82752_2503_1_0 ec82752_2503_1_62 (ec82752_2503_1_140 P) (ec82752_2503_1_492 P))) (ec82752_2503_1_387 P (ec82752_2503_1_72 P) ec82752_2503_1_187 (nat_lit 256) (ec82752_2503_1_376 P ec82752_2503_1_43 (ec82752_2503_1_72 P) (ec82752_2503_1_254 P) (ec82752_2503_1_375 P))) (ec82752_2503_1_573 P)

theorem ec82752_2503_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_381 P) ec82752_2503_1_280 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_381 P) (Nat.add ec82752_2503_1_298 ec82752_2503_1_280) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_2503_1_381 P) ec82752_2503_1_298 ec82752_2503_1_280 Bool.true Bool.false (ec82752_2503_1_574 P)

theorem ec82752_2503_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_381 P) (Nat.add ec82752_2503_1_298 ec82752_2503_1_280) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_575 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_2503_1_381 P) ec82752_2503_1_267 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_2503_1_381 P) (ec82752_2503_1_72 P) (ec82752_2503_1_52 P) ec82752_2503_1_182 ec82752_2503_1_112 (ec82752_2503_1_380 P ec82752_2503_1_43 (ec82752_2503_1_72 P) (ec82752_2503_1_254 P) (ec82752_2503_1_375 P)) (ec82752_2503_1_376 P (nat_lit 1) (ec82752_2503_1_52 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_2503_1_506 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec82752_2503_1_42 P) (ec82752_2503_1_10 P) (ec82752_2503_1_5 P) (ec82752_2503_1_542 P))))

theorem ec82752_2503_1_577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_2503_1_101 (ec82752_2503_1_87 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_114 (ec82752_2503_1_337 P) (Nat.add ec82752_2503_1_298 ec82752_2503_1_280) ec82752_2503_1_101 (ec82752_2503_1_87 P) (Nat.mul (nat_lit 3519) ec82752_2503_1_168) (Nat.mul (nat_lit 256) ec82752_2503_1_117) (ec82752_2503_1_387 P ec82752_2503_1_62 ec82752_2503_1_168 (nat_lit 3519) (ec82752_2503_1_376 P ec82752_2503_1_0 ec82752_2503_1_62 (ec82752_2503_1_140 P) (ec82752_2503_1_492 P))) (ec82752_2503_1_385 P (ec82752_2503_1_52 P) ec82752_2503_1_117 (nat_lit 256) (ec82752_2503_1_380 P (nat_lit 1) (ec82752_2503_1_52 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec82752_2503_1_506 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec82752_2503_1_576 P)

theorem ec82752_2503_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_438 P) (Nat.add ec82752_2503_1_142 ec82752_2503_1_196) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_2503_1_438 P) ec82752_2503_1_101 (ec82752_2503_1_87 P) ec82752_2503_1_142 ec82752_2503_1_196 (ec82752_2503_1_444 P ec82752_2503_1_62 ec82752_2503_1_126 (nat_lit 3519) (ec82752_2503_1_441 P (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec82752_2503_1_511 P))) (ec82752_2503_1_445 P (ec82752_2503_1_52 P) ec82752_2503_1_160 (nat_lit 256) (ec82752_2503_1_437 P ec82752_2503_1_25 (ec82752_2503_1_52 P) ec82752_2503_1_153 (ec82752_2503_1_501 P))) (ec82752_2503_1_577 P)

theorem ec82752_2503_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_438 P) (Nat.mul (Nat.succ (nat_lit 299)) ec82752_2503_1_275) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_442 P ec82752_2503_1_275 Bool.true (nat_lit 299) (ec82752_2503_1_578 P)

theorem ec82752_2503_1_580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_438 P) ec82752_2503_1_307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_438 P) (Nat.add ec82752_2503_1_294 ec82752_2503_1_307) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_2503_1_438 P) ec82752_2503_1_294 ec82752_2503_1_307 Bool.true Bool.false (ec82752_2503_1_579 P)

theorem ec82752_2503_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_438 P) (Nat.add ec82752_2503_1_294 ec82752_2503_1_307) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_580 P (ec82752_2503_1_442 P ec82752_2503_1_282 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_2503_1_438 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec82752_2503_1_52 P)) (ec82752_2503_1_257 P) ec82752_2503_1_194 ec82752_2503_1_204 (ec82752_2503_1_444 P (ec82752_2503_1_52 P) ec82752_2503_1_172 (nat_lit 300) (ec82752_2503_1_441 P ec82752_2503_1_25 (ec82752_2503_1_52 P) ec82752_2503_1_153 (ec82752_2503_1_501 P))) (ec82752_2503_1_437 P ec82752_2503_1_41 (ec82752_2503_1_257 P) (ec82752_2503_1_253 P) (ec82752_2503_1_436 P)) (ec82752_2503_1_211 P).2.1))

theorem ec82752_2503_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_2503_1_106 (ec82752_2503_1_268 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec82752_2503_1_78 (ec82752_2503_1_399 P) (Nat.add ec82752_2503_1_294 ec82752_2503_1_307) ec82752_2503_1_106 (ec82752_2503_1_268 P) (Nat.mul (nat_lit 263925) ec82752_2503_1_124) (Nat.mul (nat_lit 64) ec82752_2503_1_200) (ec82752_2503_1_445 P ec82752_2503_1_62 ec82752_2503_1_124 (nat_lit 263925) (ec82752_2503_1_437 P (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec82752_2503_1_511 P))) (ec82752_2503_1_444 P (ec82752_2503_1_257 P) ec82752_2503_1_200 (nat_lit 64) (ec82752_2503_1_441 P ec82752_2503_1_41 (ec82752_2503_1_257 P) (ec82752_2503_1_253 P) (ec82752_2503_1_436 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec82752_2503_1_582 P)

theorem ec82752_2503_1_585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) (Nat.add ec82752_2503_1_209 ec82752_2503_1_244) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_484 P ec82752_2503_1_106 (ec82752_2503_1_268 P) ec82752_2503_1_209 ec82752_2503_1_244 (ec82752_2503_1_482 P ec82752_2503_1_62 ec82752_2503_1_149 (nat_lit 263925) (ec82752_2503_1_477 P (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec82752_2503_1_538 P))) (ec82752_2503_1_481 P (ec82752_2503_1_257 P) ec82752_2503_1_231 (nat_lit 64) (ec82752_2503_1_478 P ec82752_2503_1_83 (ec82752_2503_1_257 P) ec82752_2503_1_402 (ec82752_2503_1_476 P))) (ec82752_2503_1_584 P)

theorem ec82752_2503_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) (Nat.mul (Nat.succ (nat_lit 9)) ec82752_2503_1_325) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_485 P ec82752_2503_1_325 Bool.true (nat_lit 9) (ec82752_2503_1_585 P)

theorem ec82752_2503_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) ec82752_2503_1_226 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) (Nat.add ec82752_2503_1_344 ec82752_2503_1_226) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_483 P ec82752_2503_1_344 ec82752_2503_1_226 Bool.true Bool.true (ec82752_2503_1_586 P)

theorem ec82752_2503_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) (Nat.add ec82752_2503_1_344 ec82752_2503_1_226) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_587 P (ec82752_2503_1_485 P ec82752_2503_1_210 Bool.true (nat_lit 2610577) (ec82752_2503_1_484 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_2503_1_62 (nat_lit 0) ec82752_2503_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_2503_1_480 P)) (ec82752_2503_1_539 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec82752_2503_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_480 P) (Nat.add ec82752_2503_1_404 ec82752_2503_1_403) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_483 P ec82752_2503_1_404 ec82752_2503_1_403 Bool.true Bool.true (ec82752_2503_1_483 P ec82752_2503_1_237 ec82752_2503_1_333 Bool.false Bool.true (ec82752_2503_1_485 P ec82752_2503_1_225 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_2503_1_480 P) ec82752_2503_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_2503_1_188 (nat_lit 0) (ec82752_2503_1_477 P ec82752_2503_1_12 ec82752_2503_1_98 ec82752_2503_1_150 (ec82752_2503_1_537 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec82752_2503_1_480 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec82752_2503_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec82752_2503_1_485 P ec82752_2503_1_314 Bool.true (nat_lit 4095) (ec82752_2503_1_484 P ec82752_2503_1_265 ec82752_2503_1_94 ec82752_2503_1_230 ec82752_2503_1_185 (ec82752_2503_1_482 P ec82752_2503_1_252 ec82752_2503_1_221 (nat_lit 10) (ec82752_2503_1_477 P ec82752_2503_1_39 ec82752_2503_1_252 ec82752_2503_1_269 (ec82752_2503_1_515 P))) (ec82752_2503_1_481 P ec82752_2503_1_62 ec82752_2503_1_155 (nat_lit 7) (ec82752_2503_1_539 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec82752_2503_1_47 ec82752_2503_1_345 (Nat.add ec82752_2503_1_157 ec82752_2503_1_110) ec82752_2503_1_265 ec82752_2503_1_94 (Nat.mul (nat_lit 10) ec82752_2503_1_133) (Nat.mul (nat_lit 7) ec82752_2503_1_79) (ec82752_2503_1_386 ec82752_2503_1_252 ec82752_2503_1_133 (nat_lit 10) (ec82752_2503_1_383 ec82752_2503_1_26 ec82752_2503_1_252 ec82752_2503_1_164 ec82752_2503_1_373)) (ec82752_2503_1_388 ec82752_2503_1_62 ec82752_2503_1_79 (nat_lit 7) (ec82752_2503_1_382 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec82752_2503_1_493)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec82752_2503_1_374 ec82752_2503_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec82752_2503_1_62) ec82752_2503_1_157 ec82752_2503_1_110 (ec82752_2503_1_388 ec82752_2503_1_252 ec82752_2503_1_116 (nat_lit 100) (ec82752_2503_1_382 ec82752_2503_1_26 ec82752_2503_1_252 ec82752_2503_1_164 ec82752_2503_1_373)) (ec82752_2503_1_386 ec82752_2503_1_62 ec82752_2503_1_81 (nat_lit 70) (ec82752_2503_1_383 (nat_lit 1) ec82752_2503_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec82752_2503_1_493)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec82752_2503_1_588 P)

theorem ec82752_2503_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_2503_1_322 (ec82752_2503_1_257 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec82752_2503_1_127 (ec82752_2503_1_473 P) (Nat.add ec82752_2503_1_404 ec82752_2503_1_403) ec82752_2503_1_322 (ec82752_2503_1_257 P) (Nat.add ec82752_2503_1_207 ec82752_2503_1_233) (ec82752_2503_1_138 ec82752_2503_1_83) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec82752_2503_1_480 P) ec82752_2503_1_98 ec82752_2503_1_262 ec82752_2503_1_207 ec82752_2503_1_233 (ec82752_2503_1_478 P ec82752_2503_1_12 ec82752_2503_1_98 ec82752_2503_1_150 (ec82752_2503_1_537 P)) (ec82752_2503_1_481 P ec82752_2503_1_252 ec82752_2503_1_219 (nat_lit 64) (ec82752_2503_1_478 P ec82752_2503_1_39 ec82752_2503_1_252 ec82752_2503_1_269 (ec82752_2503_1_515 P)))) (ec82752_2503_1_477 P ec82752_2503_1_83 (ec82752_2503_1_257 P) ec82752_2503_1_402 (ec82752_2503_1_476 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec82752_2503_1_590 P)

theorem ec82752_2503_1_592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_2503_1_247 P) ec82752_2503_1_89 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec82752_2503_1_247 P) ec82752_2503_1_89) (ec82752_2503_1_257 P) ec82752_2503_1_322 (ec82752_2503_1_40 (nat_lit 64) (ec82752_2503_1_247 P) ec82752_2503_1_62 ((ec82752_2503_1_211 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_2503_1_42 P) (ec82752_2503_1_10 P) (ec82752_2503_1_542 P) (ec82752_2503_1_5 P)))) (ec82752_2503_1_591 P)

theorem ec82752_2503_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec82752_2503_1_89 (ec82752_2503_1_247 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec82752_2503_1_247 P) ec82752_2503_1_89 (ec82752_2503_1_592 P)

theorem ec82752_2503_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_286 ec82752_2503_1_300) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_561 P (ec82752_2503_1_593 P)

theorem ec82752_2503_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.mul (Nat.succ (nat_lit 24)) ec82752_2503_1_428) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_533 P ec82752_2503_1_428 Bool.true (nat_lit 24) (ec82752_2503_1_594 P)

theorem ec82752_2503_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_491 ec82752_2503_1_443) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_529 P ec82752_2503_1_491 ec82752_2503_1_443 Bool.false Bool.true (ec82752_2503_1_531 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec82752_2503_1_332 P) (ec82752_2503_1_35 P)) (ec82752_2503_1_372 P) ec82752_2503_1_472 ec82752_2503_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec82752_2503_1_526 P) (ec82752_2503_1_332 P) (ec82752_2503_1_35 P) ec82752_2503_1_357 ec82752_2503_1_346 (ec82752_2503_1_525 P ec82752_2503_1_239 (ec82752_2503_1_332 P) (ec82752_2503_1_521 P) (ec82752_2503_1_524 P)) (ec82752_2503_1_525 P ec82752_2503_1_216 (ec82752_2503_1_35 P) (ec82752_2503_1_509 P) (ec82752_2503_1_543 P))) (ec82752_2503_1_528 P ec82752_2503_1_235 (ec82752_2503_1_372 P) (ec82752_2503_1_514 P) (ec82752_2503_1_540 P)) ((ec82752_2503_1_342 P).2.2.2.2.2.2.2.2.2.2.1 (ec82752_2503_1_496 P))) (ec82752_2503_1_595 P)

theorem ec82752_2503_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_487 ec82752_2503_1_504) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_562 P (ec82752_2503_1_596 P)

theorem ec82752_2503_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_2503_1_526 P) (Nat.add ec82752_2503_1_490 ec82752_2503_1_517) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_2503_1_583 P (ec82752_2503_1_597 P)

theorem ec82752_2503_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (i : Fin (ec82752_2503_1_3 P)), @Ne.{1} (Fin (ec82752_2503_1_3 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → @Exists.{1} (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int) fun (R : Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int) ↦ And (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.fin P C f A) C i (fun (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ @HMul.hMul.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@instHMul.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (ec82752_2503_1_8 P g i) (@OAI.NumberTheory.ABC.Decoder.simple.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing k (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.node P C f A j))) (fun (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ @HMul.hMul.{0, 0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@instHMul.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (@OAI.LinearAlgebra.Unitriangular.instMul.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (ec82752_2503_1_8 P g i) (@OAI.NumberTheory.ABC.Decoder.simple.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing k (@HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd) (ec82752_2503_1_600 P t i) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.node P C f A j)))) R (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (@Eq.{1} (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ZMod (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.modulus P C i))) (@OAI.NumberTheory.ABC.Transport.red (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.modulus P C i) R) (@OAI.NumberTheory.ABC.Transport.red (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.modulus P C i) (ec82752_2503_1_605 P C f A t))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (i : Fin (ec82752_2503_1_3 P)) (hi : @Ne.{1} (Fin (ec82752_2503_1_3 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.helper P C f A i hi k (ec82752_2503_1_8 P g i) t (ec82752_2503_1_600 P t i) (ec82752_2503_1_605 P C f A t) (@Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec82752_2503_1_603 P t i) (ec82752_2503_1_368 P)) fun (h : Not (@LE.le.{0} Real Real.instLE (ec82752_2503_1_603 P t i) (ec82752_2503_1_368 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1844674407370955163268) ec82752_2503_1_249 (ec82752_2503_1_522 P) (Nat.add ec82752_2503_1_519 ec82752_2503_1_536) (ec82752_2503_1_529 P ec82752_2503_1_519 ec82752_2503_1_536 Bool.true Bool.true (ec82752_2503_1_529 P ec82752_2503_1_486 ec82752_2503_1_508 Bool.true Bool.false (ec82752_2503_1_529 P ec82752_2503_1_470 ec82752_2503_1_303 Bool.false Bool.true (ec82752_2503_1_535 P (ec82752_2503_1_372 P) (ec82752_2503_1_371 P) ec82752_2503_1_351 ec82752_2503_1_323 (ec82752_2503_1_525 P ec82752_2503_1_235 (ec82752_2503_1_372 P) (ec82752_2503_1_514 P) (ec82752_2503_1_540 P)) (ec82752_2503_1_528 P ec82752_2503_1_170 (ec82752_2503_1_371 P) (ec82752_2503_1_494 P) (ec82752_2503_1_545 P)) (ec82752_2503_1_40 (nat_lit 0) (ec82752_2503_1_358 P) (ec82752_2503_1_364 P) (ec82752_2503_1_496 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken (ec82752_2503_1_358 P) (ec82752_2503_1_364 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec82752_2503_1_159 (ec82752_2503_1_615 P t i) (Nat.add ec82752_2503_1_471 ec82752_2503_1_449) (ec82752_2503_1_358 P) (ec82752_2503_1_364 P) (ec82752_2503_1_180 ec82752_2503_1_128) (ec82752_2503_1_179 ec82752_2503_1_54) (ec82752_2503_1_635 P t i ec82752_2503_1_128 (ec82752_2503_1_358 P) (ec82752_2503_1_637 P t i) (ec82752_2503_1_626 P t i)) (ec82752_2503_1_630 P t i ec82752_2503_1_54 (ec82752_2503_1_364 P) (ec82752_2503_1_627 P t i) (ec82752_2503_1_640 P t i)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec82752_2503_1_632 P t i ec82752_2503_1_471 ec82752_2503_1_449 Bool.false Bool.true (ec82752_2503_1_632 P t i ec82752_2503_1_327 ec82752_2503_1_360 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec82752_2503_1_639 P t i) (ec82752_2503_1_379 P) (ec82752_2503_1_364 P) ec82752_2503_1_215 ec82752_2503_1_234 (ec82752_2503_1_630 P t i ec82752_2503_1_19 (ec82752_2503_1_379 P) (ec82752_2503_1_636 P t i) (ec82752_2503_1_628 P t i)) (ec82752_2503_1_635 P t i ec82752_2503_1_54 (ec82752_2503_1_364 P) (ec82752_2503_1_627 P t i) (ec82752_2503_1_640 P t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_2503_1_364 P)).2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec82752_2503_1_639 P t i) (ec82752_2503_1_358 P) (ec82752_2503_1_377 P) ec82752_2503_1_250 ec82752_2503_1_245 (ec82752_2503_1_630 P t i ec82752_2503_1_128 (ec82752_2503_1_358 P) (ec82752_2503_1_637 P t i) (ec82752_2503_1_626 P t i)) (ec82752_2503_1_635 P t i ec82752_2503_1_74 (ec82752_2503_1_377 P) (ec82752_2503_1_631 P t i) (ec82752_2503_1_634 P t i)) (ec82752_2503_1_367 P).2)) (ec82752_2503_1_632 P t i ec82752_2503_1_329 ec82752_2503_1_299 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_2503_1_639 P t i) (ec82752_2503_1_377 P) (ec82752_2503_1_629 P t i) ec82752_2503_1_243 ec82752_2503_1_197 (ec82752_2503_1_630 P t i ec82752_2503_1_74 (ec82752_2503_1_377 P) (ec82752_2503_1_631 P t i) (ec82752_2503_1_634 P t i)) (ec82752_2503_1_635 P t i (nat_lit 1) (ec82752_2503_1_629 P t i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec82752_2503_1_633 P t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec82752_2503_1_368 P) (ec82752_2503_1_638 P t i) (ec82752_2503_1_641 P t i h) (ec82752_2503_1_369 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec82752_2503_1_639 P t i) (ec82752_2503_1_629 P t i) (ec82752_2503_1_379 P) ec82752_2503_1_201 ec82752_2503_1_214 (ec82752_2503_1_630 P t i (nat_lit 1) (ec82752_2503_1_629 P t i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec82752_2503_1_633 P t i)) (ec82752_2503_1_635 P t i ec82752_2503_1_19 (ec82752_2503_1_379 P) (ec82752_2503_1_636 P t i) (ec82752_2503_1_628 P t i)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec82752_2503_1_638 P t i) (ec82752_2503_1_366 P) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.small_shift P t i hi) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_2503_1_368 P) (ec82752_2503_1_638 P t i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec82752_2503_1_368 P) (ec82752_2503_1_369 P)) (ec82752_2503_1_641 P t i h)))))))))) (ec82752_2503_1_533 P ec82752_2503_1_289 Bool.true (nat_lit 461168601842738790399) (ec82752_2503_1_532 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec82752_2503_1_62 (nat_lit 0) ec82752_2503_1_277 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec82752_2503_1_526 P)) (ec82752_2503_1_528 P ec82752_2503_1_4 ec82752_2503_1_62 (ec82752_2503_1_343 P) (ec82752_2503_1_550 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec82752_2503_1_589 P)) (ec82752_2503_1_598 P)) (@Eq.refl.{1} Bool Bool.true)) (@Eq.mpr.{0} (@Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_96 t (ec82752_2503_1_600 P t i))) (@Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_96 t (ec82752_2503_1_614 P t i))) (@id.{0} (@Eq.{1} Prop (@Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_96 t (ec82752_2503_1_600 P t i))) (@Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_96 t (ec82752_2503_1_614 P t i)))) (@ec82752_2503_1_23 (ec82752_2503_1_600 P t i) (ec82752_2503_1_614 P t i) (fun (_a : Int) ↦ @Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_96 t _a)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.shift.eq_1 P t i))) (@Eq.mpr.{0} (@Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_96 t (ec82752_2503_1_614 P t i))) (@Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_610 P t i)) ((by (try delta OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label); exact (@ec82752_2503_1_23 (@ite.{1} Int (@Eq.{1} (Fin (ec82752_2503_1_3 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec82752_2503_1_602 P i) t (ec82752_2503_1_609 P t i)) (ec82752_2503_1_609 P t i) (fun (_a : Int) ↦ @Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_96 t _a)) (@if_neg.{1} (@Eq.{1} (Fin (ec82752_2503_1_3 P)) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (ec82752_2503_1_602 P i) hi Int t (ec82752_2503_1_609 P t i))))) (@dvd_trans.{0} Int Int.instSemigroup (ec82752_2503_1_601 P i) (ec82752_2503_1_606 P i) (ec82752_2503_1_610 P t i) (@cast.{0} (@Dvd.dvd.{0} Nat Nat.instDvd (ec82752_2503_1_599 P i) (ec82752_2503_1_604 P i)) (@Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_606 P i)) (@Eq.symm.{1} Prop (@Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_606 P i)) (@Dvd.dvd.{0} Nat Nat.instDvd (ec82752_2503_1_599 P i) (ec82752_2503_1_604 P i)) (@propext (@Dvd.dvd.{0} Int Int.instDvd (ec82752_2503_1_601 P i) (ec82752_2503_1_606 P i)) (@Dvd.dvd.{0} Nat Nat.instDvd (ec82752_2503_1_599 P i) (ec82752_2503_1_604 P i)) (@Int.ofNat_dvd (ec82752_2503_1_599 P i) (ec82752_2503_1_604 P i)))) (@dvd_pow_self.{0} Nat Nat.instMonoid (ec82752_2503_1_599 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@NeZero.ne.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.s_ne_zero P)))) (@Int.dvd_self_sub_emod t (ec82752_2503_1_606 P i))))) (@Or.inl (@Eq.{1} (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int) (ec82752_2503_1_605 P C f A t) (ec82752_2503_1_605 P C f A t)) (And (@Eq.{1} Int t ec82752_2503_1_45) (@Eq.{1} (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int) (ec82752_2503_1_605 P C f A t) (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int) (nat_lit 1) (@One.toOfNat1.{0} (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int) (@Matrix.one.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.dec P C f A) (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int Int.instSemiring)) (@AddMonoidWithOne.toOne.{0} Int (@AddGroupWithOne.toAddMonoidWithOne.{0} Int (@Ring.toAddGroupWithOne.{0} Int Int.instRing)))))))) (@rfl.{1} (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int) (ec82752_2503_1_605 P C f A t)))

theorem ec82752_2503_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_405 P C f A g k) (ec82752_2503_1_455 P C f A g k t) (ec82752_2503_1_236 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (A : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern P C f) (g : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (t : Int) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport.mk P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_405 P C f A g k) (ec82752_2503_1_455 P C f A g k t) (ec82752_2503_1_236 f) (ec82752_2503_1_63 P C f A t) (@Eq.mpr.{0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_401 P C f A g k) (ec82752_2503_1_458 P C f A g k t) (ec82752_2503_1_63 P C f A t) (ec82752_2503_1_236 f)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_396 P C f A g k) (ec82752_2503_1_417 P C f A g k t) (ec82752_2503_1_63 P C f A t) (ec82752_2503_1_236 f)) (@id.{0} (@Eq.{1} Prop (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_401 P C f A g k) (ec82752_2503_1_458 P C f A g k t) (ec82752_2503_1_63 P C f A t) (ec82752_2503_1_236 f)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_396 P C f A g k) (ec82752_2503_1_417 P C f A g k t) (ec82752_2503_1_63 P C f A t) (ec82752_2503_1_236 f))) (@ec82752_2503_1_13 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_401 P C f A g k) (ec82752_2503_1_458 P C f A g k t) (ec82752_2503_1_63 P C f A t)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_396 P C f A g k) (ec82752_2503_1_417 P C f A g k t) (ec82752_2503_1_63 P C f A t)) (@congrFun'.{1, 1} (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int) (Real → Prop) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_401 P C f A g k) (ec82752_2503_1_458 P C f A g k t)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_396 P C f A g k) (ec82752_2503_1_417 P C f A g k t)) (@congr.{1, 1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int → Real → Prop) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_401 P C f A g k)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) (ec82752_2503_1_396 P C f A g k)) (ec82752_2503_1_458 P C f A g k t) (ec82752_2503_1_417 P C f A g k t) (@congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ((@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Matrix.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) Int → Real → Prop) (ec82752_2503_1_401 P C f A g k) (ec82752_2503_1_396 P C f A g k) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.BoundedTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (@ec82752_2503_1_192 P C f A (ec82752_2503_1_401 P C f A g k) (ec82752_2503_1_396 P C f A g k) fun (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ @congrFun'.{1, 1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec82752_2503_1_339 P g) (ec82752_2503_1_315 P g) (ec82752_2503_1_397 P g) (ec82752_2503_1_59 P k (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.node P C f A j)))) (@ec82752_2503_1_192 P C f A (ec82752_2503_1_458 P C f A g k t) (ec82752_2503_1_417 P C f A g k t) fun (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ @congr.{1, 1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec82752_2503_1_339 P g) (ec82752_2503_1_315 P g) (ec82752_2503_1_643 P k (ec82752_2503_1_647 P C f A t j)) (ec82752_2503_1_643 P k (ec82752_2503_1_646 P C f A t j)) (ec82752_2503_1_397 P g) (@ec82752_2503_1_85 P (ec82752_2503_1_647 P C f A t j) (ec82752_2503_1_646 P C f A t j) (ec82752_2503_1_643 P k) (@ec82752_2503_1_7 (ec82752_2503_1_644 P t) (ec82752_2503_1_92 t) (@ec82752_2503_1_34 (ec82752_2503_1_50 P t) t ec82752_2503_1_86 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.shift_star P t)) (ec82752_2503_1_645 P C f A j))))) (ec82752_2503_1_63 P C f A t)) (ec82752_2503_1_236 f))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.star P C f A k g t ht)) (ec82752_2503_1_642 P C f A g k t)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Corrected Hermite matrices at the helpers, the original at target. -/
lemma raw (g : Mask P) (k : Fin P.s) (t : ℤ)
    (ht : |(t : ℝ)| ≤ exp (f ^ 100 * P.H)) :
    CongruentTransport C
      (fun i j => point A g k 0 j i)
      (fun i j => point A g k t j i)
      (f ^ 4) := by
  exact (@Eq.mpr (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_251 P C f A g k) (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_2503_1_84 P C f A g k t j i) (ec82752_2503_1_236 f)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_405 P C f A g k) (ec82752_2503_1_455 P C f A g k t) (ec82752_2503_1_236 f)) (@id (@Eq Prop (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_251 P C f A g k) (fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_2503_1_84 P C f A g k t j i) (ec82752_2503_1_236 f)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_405 P C f A g k) (ec82752_2503_1_455 P C f A g k t) (ec82752_2503_1_236 f))) (@ec82752_2503_1_13 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_251 P C f A g k) fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_2503_1_84 P C f A g k t j i) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_405 P C f A g k) (ec82752_2503_1_455 P C f A g k t)) (@congrFun' (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (Real → Prop) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_251 P C f A g k)) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C (ec82752_2503_1_405 P C f A g k)) (@congrArg (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) ((OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) → Real → Prop) (ec82752_2503_1_251 P C f A g k) (ec82752_2503_1_405 P C f A g k) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.CongruentTransport P (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) (ec82752_2503_1_37 P C f A) C) (@funext (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (fun (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (fun (x : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x_1 : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_2503_1_306 P (ec82752_2503_1_8 P g x) (ec82752_2503_1_59 P k (ec82752_2503_1_86 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.shift P ec82752_2503_1_45 x) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.node P C f A x_1)))) (ec82752_2503_1_405 P C f A g k) fun (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @ec82752_2503_1_192 P C f A (fun (x : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_2503_1_652 P g i (ec82752_2503_1_649 P k (ec82752_2503_1_651 P i (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.node P C f A x)))) (fun (x : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ ec82752_2503_1_652 P g i (ec82752_2503_1_649 P k (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.node P C f A x))) fun (j : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.SamplingPattern.J P C f A) ↦ @congrArg (@OAI.NumberTheory.ABC.Decoder.G (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (ec82752_2503_1_653 P k (ec82752_2503_1_656 P C f A i j)) (ec82752_2503_1_653 P k (ec82752_2503_1_655 P C f A j)) (ec82752_2503_1_652 P g i) (@ec82752_2503_1_85 P (ec82752_2503_1_656 P C f A i j) (ec82752_2503_1_655 P C f A j) (ec82752_2503_1_653 P k) (@Eq.trans Int (ec82752_2503_1_656 P C f A i j) (ec82752_2503_1_173 (ec82752_2503_1_655 P C f A j)) (ec82752_2503_1_655 P C f A j) (@ec82752_2503_1_7 (ec82752_2503_1_654 P i) ec82752_2503_1_173 (@ec82752_2503_1_34 (ec82752_2503_1_650 P i) ec82752_2503_1_45 ec82752_2503_1_86 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.shift_zero P i)) (ec82752_2503_1_655 P C f A j)) (@zero_add Int (@AddMonoid.toAddZeroClass Int Int.instAddMonoid) (ec82752_2503_1_655 P C f A j)))))) (ec82752_2503_1_455 P C f A g k t)) (ec82752_2503_1_236 f))) (ec82752_2503_1_648 P C f A g k t ht))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

namespace Range

variable {P}
  {u : ℝ}

@[reducible] noncomputable def ec91734_2524_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_46

@[reducible] noncomputable def ec91734_2524_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_45

@[reducible] noncomputable def ec91734_2524_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_46

@[reducible] noncomputable def ec91734_2524_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_37

@[reducible] noncomputable def ec91734_2524_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_37

@[reducible] noncomputable def ec91734_2524_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_45

@[reducible] noncomputable def ec91734_2524_1_68 :
    Nat :=
  ec91734_2524_1_66 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_72 :
    Nat :=
  ec91734_2524_1_62 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_74 :
    Nat :=
  ec91734_2524_1_58 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_75 :
    Nat :=
  ec91734_2524_1_55 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_82 :
    Nat :=
  ec91734_2524_1_61 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_88 :
    Nat :=
  ec91734_2524_1_63 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_87

@[reducible] noncomputable def ec91734_2524_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_85

@[reducible] noncomputable def ec91734_2524_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_80

@[reducible] noncomputable def ec91734_2524_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_80

@[reducible] noncomputable def ec91734_2524_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_84

@[reducible] noncomputable def ec91734_2524_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_85

@[reducible] noncomputable def ec91734_2524_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_84

@[reducible] noncomputable def ec91734_2524_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_78

@[reducible] noncomputable def ec91734_2524_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_76

@[reducible] noncomputable def ec91734_2524_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_76

@[reducible] noncomputable def ec91734_2524_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_78

@[reducible] noncomputable def ec91734_2524_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_87

@[reducible] noncomputable def ec91734_2524_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_73

@[reducible] noncomputable def ec91734_2524_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_73

@[reducible] noncomputable def ec91734_2524_1_119 :
    Nat :=
  ec91734_2524_1_55 ec91734_2524_1_26

@[reducible] noncomputable def ec91734_2524_1_120 :
    Nat :=
  ec91734_2524_1_102 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_121 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2524_1_88

@[reducible] noncomputable def ec91734_2524_1_122 :
    Nat :=
  ec91734_2524_1_114 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_124 :
    Nat :=
  ec91734_2524_1_110 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_125 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec91734_2524_1_74

@[reducible] noncomputable def ec91734_2524_1_126 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2524_1_68

@[reducible] noncomputable def ec91734_2524_1_127 :
    Nat :=
  ec91734_2524_1_107 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_128 :
    Nat :=
  ec91734_2524_1_90 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_131 :
    Nat :=
  Nat.mul (nat_lit 70) ec91734_2524_1_82

@[reducible] noncomputable def ec91734_2524_1_132 :
    Nat :=
  ec91734_2524_1_95 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_137 :
    Nat :=
  Nat.mul (nat_lit 206150144) ec91734_2524_1_72

@[reducible] noncomputable def ec91734_2524_1_138 :
    Nat :=
  ec91734_2524_1_101 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_139 :
    Nat :=
  ec91734_2524_1_63 ec91734_2524_1_24

@[reducible] noncomputable def ec91734_2524_1_140 :
    Nat :=
  ec91734_2524_1_108 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_143 :
    Nat :=
  ec91734_2524_1_112 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_146 :
    Nat :=
  ec91734_2524_1_104 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_147 :
    Nat :=
  ec91734_2524_1_103 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_150 :
    Nat :=
  ec91734_2524_1_91 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_151 :
    Nat :=
  ec91734_2524_1_100 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_152 :
    Nat :=
  ec91734_2524_1_61 ec91734_2524_1_26

@[reducible] noncomputable def ec91734_2524_1_154 :
    Nat :=
  ec91734_2524_1_66 ec91734_2524_1_3

@[reducible] noncomputable def ec91734_2524_1_155 :
    Nat :=
  ec91734_2524_1_109 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_156 :
    Nat :=
  ec91734_2524_1_62 ec91734_2524_1_24

@[reducible] noncomputable def ec91734_2524_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_123

@[reducible] noncomputable def ec91734_2524_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_148

@[reducible] noncomputable def ec91734_2524_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_148

@[reducible] noncomputable def ec91734_2524_1_160 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_123

@[reducible] noncomputable def ec91734_2524_1_161 :
    Nat :=
  ec91734_2524_1_159 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_163 :
    Nat :=
  ec91734_2524_1_108 ec91734_2524_1_15

@[reducible] noncomputable def ec91734_2524_1_165 :
    Nat :=
  ec91734_2524_1_107 ec91734_2524_1_15

@[reducible] noncomputable def ec91734_2524_1_166 :
    Nat :=
  ec91734_2524_1_95 ec91734_2524_1_22

@[reducible] noncomputable def ec91734_2524_1_168 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_2524_1_120

@[reducible] noncomputable def ec91734_2524_1_171 :
    Nat :=
  ec91734_2524_1_103 ec91734_2524_1_11

@[reducible] noncomputable def ec91734_2524_1_172 :
    Nat :=
  Nat.mul (nat_lit 404685) ec91734_2524_1_146

@[reducible] noncomputable def ec91734_2524_1_174 :
    Nat :=
  ec91734_2524_1_102 ec91734_2524_1_12

@[reducible] noncomputable def ec91734_2524_1_176 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_2524_1_151

@[reducible] noncomputable def ec91734_2524_1_179 :
    Nat :=
  ec91734_2524_1_90 ec91734_2524_1_16

@[reducible] noncomputable def ec91734_2524_1_180 :
    Nat :=
  Nat.mul (nat_lit 404685) ec91734_2524_1_143

@[reducible] noncomputable def ec91734_2524_1_182 :
    Nat :=
  ec91734_2524_1_112 ec91734_2524_1_7

@[reducible] noncomputable def ec91734_2524_1_185 :
    Nat :=
  ec91734_2524_1_100 ec91734_2524_1_22

@[reducible] noncomputable def ec91734_2524_1_188 :
    Nat :=
  ec91734_2524_1_157 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_189 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2524_1_119

@[reducible] noncomputable def ec91734_2524_1_191 :
    Nat :=
  ec91734_2524_1_158 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_192 :
    Nat :=
  ec91734_2524_1_104 ec91734_2524_1_9

@[reducible] noncomputable def ec91734_2524_1_195 :
    Nat :=
  ec91734_2524_1_91 ec91734_2524_1_12

@[reducible] noncomputable def ec91734_2524_1_196 :
    Nat :=
  ec91734_2524_1_110 ec91734_2524_1_16

@[reducible] noncomputable def ec91734_2524_1_197 :
    Nat :=
  Nat.mul (nat_lit 206150144) ec91734_2524_1_147

@[reducible] noncomputable def ec91734_2524_1_198 :
    Nat :=
  ec91734_2524_1_109 ec91734_2524_1_9

@[reducible] noncomputable def ec91734_2524_1_199 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91734_2524_1_155

@[reducible] noncomputable def ec91734_2524_1_201 :
    Nat :=
  ec91734_2524_1_114 ec91734_2524_1_7

@[reducible] noncomputable def ec91734_2524_1_202 :
    Nat :=
  Nat.mul (nat_lit 206150144) ec91734_2524_1_138

@[reducible] noncomputable def ec91734_2524_1_204 :
    Nat :=
  ec91734_2524_1_160 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_205 :
    Nat :=
  Nat.mul (nat_lit 20493) ec91734_2524_1_128

@[reducible] noncomputable def ec91734_2524_1_206 :
    Nat :=
  ec91734_2524_1_8 ec91734_2524_1_126

@[reducible] noncomputable def ec91734_2524_1_208 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 206150143)) ec91734_2524_1_121

@[reducible] noncomputable def ec91734_2524_1_210 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_162

@[reducible] noncomputable def ec91734_2524_1_212 :
    Nat :=
  ec91734_2524_1_210 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_213 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91734_2524_1_192

@[reducible] noncomputable def ec91734_2524_1_214 :
    Nat :=
  Nat.mul (nat_lit 128) ec91734_2524_1_198

@[reducible] noncomputable def ec91734_2524_1_215 :
    Nat :=
  ec91734_2524_1_90 ec91734_2524_1_48

@[reducible] noncomputable def ec91734_2524_1_216 :
    Nat :=
  ec91734_2524_1_159 ec91734_2524_1_23

@[reducible] noncomputable def ec91734_2524_1_217 :
    Nat :=
  ec91734_2524_1_110 ec91734_2524_1_48

@[reducible] noncomputable def ec91734_2524_1_218 :
    Nat :=
  ec91734_2524_1_112 ec91734_2524_1_39

@[reducible] noncomputable def ec91734_2524_1_219 :
    Nat :=
  ec91734_2524_1_100 ec91734_2524_1_43

@[reducible] noncomputable def ec91734_2524_1_220 :
    Nat :=
  ec91734_2524_1_160 ec91734_2524_1_10

@[reducible] noncomputable def ec91734_2524_1_221 :
    Nat :=
  Nat.mul (nat_lit 594) ec91734_2524_1_185

@[reducible] noncomputable def ec91734_2524_1_222 :
    Nat :=
  ec91734_2524_1_102 ec91734_2524_1_44

@[reducible] noncomputable def ec91734_2524_1_224 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2524_1_166

@[reducible] noncomputable def ec91734_2524_1_226 :
    Nat :=
  ec91734_2524_1_157 ec91734_2524_1_10

@[reducible] noncomputable def ec91734_2524_1_227 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2524_1_188

@[reducible] noncomputable def ec91734_2524_1_228 :
    Nat :=
  ec91734_2524_1_95 ec91734_2524_1_43

@[reducible] noncomputable def ec91734_2524_1_229 :
    Nat :=
  Nat.mul (nat_lit 61479) ec91734_2524_1_191

@[reducible] noncomputable def ec91734_2524_1_230 :
    Nat :=
  Nat.mul (nat_lit 128) ec91734_2524_1_201

@[reducible] noncomputable def ec91734_2524_1_231 :
    Nat :=
  ec91734_2524_1_103 ec91734_2524_1_49

@[reducible] noncomputable def ec91734_2524_1_232 :
    Nat :=
  Nat.mul (nat_lit 404685) ec91734_2524_1_204

@[reducible] noncomputable def ec91734_2524_1_233 :
    Nat :=
  ec91734_2524_1_109 ec91734_2524_1_54

@[reducible] noncomputable def ec91734_2524_1_234 :
    Nat :=
  Nat.mul (nat_lit 69) ec91734_2524_1_191

@[reducible] noncomputable def ec91734_2524_1_235 :
    Nat :=
  Nat.mul (nat_lit 3519) ec91734_2524_1_163

@[reducible] noncomputable def ec91734_2524_1_236 :
    Nat :=
  ec91734_2524_1_158 ec91734_2524_1_23

@[reducible] noncomputable def ec91734_2524_1_237 :
    Nat :=
  ec91734_2524_1_108 ec91734_2524_1_41

@[reducible] noncomputable def ec91734_2524_1_238 :
    Nat :=
  ec91734_2524_1_101 ec91734_2524_1_49

@[reducible] noncomputable def ec91734_2524_1_242 :
    Nat :=
  ec91734_2524_1_91 ec91734_2524_1_44

@[reducible] noncomputable def ec91734_2524_1_243 :
    Nat :=
  ec91734_2524_1_107 ec91734_2524_1_41

@[reducible] noncomputable def ec91734_2524_1_245 :
    Nat :=
  ec91734_2524_1_114 ec91734_2524_1_39

@[reducible] noncomputable def ec91734_2524_1_247 :
    Nat :=
  Nat.mul (nat_lit 7) ec91734_2524_1_188

@[reducible] noncomputable def ec91734_2524_1_249 :
    Nat :=
  ec91734_2524_1_158 ec91734_2524_1_35

@[reducible] noncomputable def ec91734_2524_1_250 :
    Nat :=
  ec91734_2524_1_210 ec91734_2524_1_17

@[reducible] noncomputable def ec91734_2524_1_251 :
    Nat :=
  ec91734_2524_1_159 ec91734_2524_1_35

@[reducible] noncomputable def ec91734_2524_1_252 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2524_1_242

@[reducible] noncomputable def ec91734_2524_1_253 :
    Nat :=
  ec91734_2524_1_160 ec91734_2524_1_47

@[reducible] noncomputable def ec91734_2524_1_254 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_2524_1_228

@[reducible] noncomputable def ec91734_2524_1_256 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2524_1_236

@[reducible] noncomputable def ec91734_2524_1_259 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2524_1_216

@[reducible] noncomputable def ec91734_2524_1_260 :
    Nat :=
  Nat.add ec91734_2524_1_220 (nat_lit 0)

@[reducible] noncomputable def ec91734_2524_1_261 :
    Nat :=
  Nat.mul (nat_lit 256) ec91734_2524_1_243

@[reducible] noncomputable def ec91734_2524_1_262 :
    Nat :=
  Nat.mul (nat_lit 6) ec91734_2524_1_215

@[reducible] noncomputable def ec91734_2524_1_263 :
    Nat :=
  ec91734_2524_1_157 ec91734_2524_1_47

@[reducible] noncomputable def ec91734_2524_1_264 :
    Nat :=
  Nat.mul (nat_lit 230) ec91734_2524_1_237

@[reducible] noncomputable def ec91734_2524_1_265 :
    Nat :=
  Nat.mul (nat_lit 12800) ec91734_2524_1_217

@[reducible] noncomputable def ec91734_2524_1_266 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3989505)) ec91734_2524_1_227

@[reducible] noncomputable def ec91734_2524_1_267 :
    Nat :=
  ec91734_2524_1_157 ec91734_2524_1_89

@[reducible] noncomputable def ec91734_2524_1_268 :
    Nat :=
  Nat.mul (nat_lit 64) ec91734_2524_1_263

@[reducible] noncomputable def ec91734_2524_1_269 :
    Nat :=
  ec91734_2524_1_158 ec91734_2524_1_69

@[reducible] noncomputable def ec91734_2524_1_272 :
    Nat :=
  ec91734_2524_1_210 ec91734_2524_1_38

@[reducible] noncomputable def ec91734_2524_1_273 :
    Nat :=
  Nat.mul (nat_lit 6400) ec91734_2524_1_251

@[reducible] noncomputable def ec91734_2524_1_274 :
    Nat :=
  ec91734_2524_1_159 ec91734_2524_1_69

@[reducible] noncomputable def ec91734_2524_1_275 :
    Nat :=
  Nat.mul (nat_lit 10) ec91734_2524_1_253

@[reducible] noncomputable def ec91734_2524_1_276 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279)) ec91734_2524_1_260

@[reducible] noncomputable def ec91734_2524_1_277 :
    Nat :=
  ec91734_2524_1_210 ec91734_2524_1_79

@[reducible] noncomputable def ec91734_2524_1_278 :
    Nat :=
  Nat.add ec91734_2524_1_156 ec91734_2524_1_137

@[reducible] noncomputable def ec91734_2524_1_279 :
    Nat :=
  Nat.add ec91734_2524_1_125 ec91734_2524_1_154

@[reducible] noncomputable def ec91734_2524_1_284 :
    Nat :=
  Nat.mul (nat_lit 128) ec91734_2524_1_267

@[reducible] noncomputable def ec91734_2524_1_291 :
    Nat :=
  ec91734_2524_1_210 ec91734_2524_1_145

@[reducible] noncomputable def ec91734_2524_1_309 :
    Nat :=
  Nat.add ec91734_2524_1_182 ec91734_2524_1_245

@[reducible] noncomputable def ec91734_2524_1_313 :
    Nat :=
  Nat.add ec91734_2524_1_264 ec91734_2524_1_127

@[reducible] noncomputable def ec91734_2524_1_315 :
    Nat :=
  Nat.add ec91734_2524_1_171 ec91734_2524_1_231

@[reducible] noncomputable def ec91734_2524_1_316 :
    Nat :=
  Nat.add ec91734_2524_1_197 ec91734_2524_1_238

@[reducible] noncomputable def ec91734_2524_1_317 :
    Nat :=
  Nat.add ec91734_2524_1_176 ec91734_2524_1_224

@[reducible] noncomputable def ec91734_2524_1_319 :
    Nat :=
  Nat.add ec91734_2524_1_180 ec91734_2524_1_230

@[reducible] noncomputable def ec91734_2524_1_320 :
    Nat :=
  Nat.add ec91734_2524_1_222 ec91734_2524_1_195

@[reducible] noncomputable def ec91734_2524_1_321 :
    Nat :=
  Nat.add ec91734_2524_1_233 ec91734_2524_1_199

@[reducible] noncomputable def ec91734_2524_1_322 :
    Nat :=
  Nat.add ec91734_2524_1_172 ec91734_2524_1_214

@[reducible] noncomputable def ec91734_2524_1_324 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_312

@[reducible] noncomputable def ec91734_2524_1_326 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_312

@[reducible] noncomputable def ec91734_2524_1_328 :
    Nat :=
  ec91734_2524_1_324 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_329 :
    Nat :=
  Nat.add ec91734_2524_1_262 ec91734_2524_1_196

@[reducible] noncomputable def ec91734_2524_1_333 :
    Nat :=
  ec91734_2524_1_326 (nat_lit 1)

@[reducible] noncomputable def ec91734_2524_1_334 :
    Nat :=
  Nat.add ec91734_2524_1_205 ec91734_2524_1_265

@[reducible] noncomputable def ec91734_2524_1_335 :
    Nat :=
  Nat.add ec91734_2524_1_168 ec91734_2524_1_252

theorem ec91734_2524_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec91734_2524_1_296) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec91734_2524_1_296 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

@[reducible] noncomputable def ec91734_2524_1_340 :
    Nat :=
  ec91734_2524_1_21 ec91734_2524_1_313

@[reducible] noncomputable def ec91734_2524_1_341 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec91734_2524_1_317

@[reducible] noncomputable def ec91734_2524_1_342 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2524_1_322

@[reducible] noncomputable def ec91734_2524_1_343 :
    Nat :=
  ec91734_2524_1_5 ec91734_2524_1_309

@[reducible] noncomputable def ec91734_2524_1_345 :
    Nat :=
  ec91734_2524_1_6 ec91734_2524_1_320

@[reducible] noncomputable def ec91734_2524_1_348 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec91734_2524_1_328

@[reducible] noncomputable def ec91734_2524_1_349 :
    Nat :=
  Nat.mul (nat_lit 70) ec91734_2524_1_333

@[reducible] noncomputable def ec91734_2524_1_350 :
    Nat :=
  Nat.add ec91734_2524_1_221 ec91734_2524_1_254

@[reducible] noncomputable def ec91734_2524_1_351 :
    Nat :=
  Nat.add (nat_lit 0) ec91734_2524_1_333

@[reducible] noncomputable def ec91734_2524_1_353 :
    Nat :=
  Nat.add ec91734_2524_1_234 ec91734_2524_1_259

@[reducible] noncomputable def ec91734_2524_1_354 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_4

@[reducible] noncomputable def ec91734_2524_1_355 :
    Nat :=
  Nat.add ec91734_2524_1_235 ec91734_2524_1_261

@[reducible] noncomputable def ec91734_2524_1_356 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_4

@[reducible] noncomputable def ec91734_2524_1_357 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec91734_2524_1_329

@[reducible] noncomputable def ec91734_2524_1_359 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec91734_2524_1_334

@[reducible] noncomputable def ec91734_2524_1_361 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_40

@[reducible] noncomputable def ec91734_2524_1_362 :
    Nat :=
  Nat.add ec91734_2524_1_256 ec91734_2524_1_249

@[reducible] noncomputable def ec91734_2524_1_363 :
    Nat :=
  Nat.add ec91734_2524_1_275 ec91734_2524_1_247

@[reducible] noncomputable def ec91734_2524_1_364 :
    Nat :=
  Nat.add ec91734_2524_1_229 ec91734_2524_1_273

@[reducible] noncomputable def ec91734_2524_1_365 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_40

@[reducible] noncomputable def ec91734_2524_1_368 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 229)) ec91734_2524_1_355

@[reducible] noncomputable def ec91734_2524_1_370 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec91734_2524_1_353

@[reducible] noncomputable def ec91734_2524_1_371 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18262276632972456099839929)) ec91734_2524_1_351

@[reducible] noncomputable def ec91734_2524_1_372 :
    Nat :=
  ec91734_2524_1_6 ec91734_2524_1_350

@[reducible] noncomputable def ec91734_2524_1_373 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_70

@[reducible] noncomputable def ec91734_2524_1_374 :
    Nat :=
  Nat.add ec91734_2524_1_232 ec91734_2524_1_284

@[reducible] noncomputable def ec91734_2524_1_375 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_70

@[reducible] noncomputable def ec91734_2524_1_376 :
    Nat :=
  ec91734_2524_1_6 ec91734_2524_1_364

@[reducible] noncomputable def ec91734_2524_1_377 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191)) ec91734_2524_1_363

@[reducible] noncomputable def ec91734_2524_1_378 :
    Nat :=
  Nat.mul (nat_lit 1) ec91734_2524_1_375

@[reducible] noncomputable def ec91734_2524_1_379 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_136

@[reducible] noncomputable def ec91734_2524_1_380 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_136

@[reducible] noncomputable def ec91734_2524_1_381 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2524_1_373

@[reducible] noncomputable def ec91734_2524_1_383 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec91734_2524_1_374

@[reducible] noncomputable def ec91734_2524_1_386 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_177

@[reducible] noncomputable def ec91734_2524_1_387 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_177

@[reducible] noncomputable def ec91734_2524_1_391 :
    Nat :=
  Nat.add ec91734_2524_1_213 ec91734_2524_1_321

@[reducible] noncomputable def ec91734_2524_1_392 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_241

@[reducible] noncomputable def ec91734_2524_1_396 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_241

@[reducible] noncomputable def ec91734_2524_1_397 :
    Nat :=
  Nat.mul (nat_lit 100) ec91734_2524_1_387

theorem ec91734_2524_1_399 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360

theorem ec91734_2524_1_400 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360

theorem ec91734_2524_1_401 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_87 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360

theorem ec91734_2524_1_402 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360 ec91734_2524_1_87 ec91734_2524_1_360 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360

theorem ec91734_2524_1_404 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_398 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_2524_1_398

theorem ec91734_2524_1_405 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_398 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_398 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_2524_1_398

@[reducible] noncomputable def ec91734_2524_1_406 :
    Nat :=
  Nat.mul (nat_lit 10000) ec91734_2524_1_396

theorem ec91734_2524_1_407 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2524_1_398

@[reducible] noncomputable def ec91734_2524_1_409 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_258

@[reducible] noncomputable def ec91734_2524_1_410 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_258

@[reducible] noncomputable def ec91734_2524_1_411 :
    Nat :=
  ec91734_2524_1_5 ec91734_2524_1_391

theorem ec91734_2524_1_412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2524_1_408 P u))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2524_1_408 P u))) (ec91734_2524_1_408 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2524_1_408 P u)

theorem ec91734_2524_1_415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2524_1_408 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ (ec91734_2524_1_412 P u).1

@[reducible] noncomputable def ec91734_2524_1_418 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_270

@[reducible] noncomputable def ec91734_2524_1_419 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_270

theorem ec91734_2524_1_420 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384

theorem ec91734_2524_1_422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_382 P) ec91734_2524_1_81 (ec91734_2524_1_382 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_144 (ec91734_2524_1_382 P)

theorem ec91734_2524_1_424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_382 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_382 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_81 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_130 (ec91734_2524_1_382 P)

theorem ec91734_2524_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_382 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_382 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_81 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_133 (ec91734_2524_1_382 P)

theorem ec91734_2524_1_428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_382 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_382 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_118 (ec91734_2524_1_382 P)

theorem ec91734_2524_1_429 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384

theorem ec91734_2524_1_430 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384 ec91734_2524_1_46 ec91734_2524_1_384 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384

theorem ec91734_2524_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_421 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2524_1_421 P)

@[reducible] noncomputable def ec91734_2524_1_432 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_281

@[reducible] noncomputable def ec91734_2524_1_433 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_281

theorem ec91734_2524_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_421 P)

theorem ec91734_2524_1_435 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2524_1_426

theorem ec91734_2524_1_436 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_426 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_2524_1_426

theorem ec91734_2524_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600580) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600580) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600580) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_37 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P)

theorem ec91734_2524_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P) ec91734_2524_1_37 (ec91734_2524_1_394 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P)

theorem ec91734_2524_1_440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600580) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600580) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600580) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_37 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P)

@[reducible] noncomputable def ec91734_2524_1_441 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_294

@[reducible] noncomputable def ec91734_2524_1_442 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_294

theorem ec91734_2524_1_443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_439 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_439 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_439 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_439 P)

theorem ec91734_2524_1_444 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403 ec91734_2524_1_45 ec91734_2524_1_403 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403

theorem ec91734_2524_1_445 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403

theorem ec91734_2524_1_448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403

@[reducible] noncomputable def ec91734_2524_1_450 :
    Nat :=
  ec91734_2524_1_326 ec91734_2524_1_303

@[reducible] noncomputable def ec91734_2524_1_451 :
    Nat :=
  ec91734_2524_1_324 ec91734_2524_1_303

@[reducible] noncomputable def ec91734_2524_1_452 :
    Nat :=
  Nat.add ec91734_2524_1_362 ec91734_2524_1_274

@[reducible] noncomputable def ec91734_2524_1_454 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec91734_2524_1_452

theorem ec91734_2524_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_414 P u) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2524_1_414 P u) ec91734_2524_1_50)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2524_1_414 P u) ec91734_2524_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91734_2524_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2524_1_414 P u)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_414 P u) → @LE.le.{0} Real Real.instLE (ec91734_2524_1_414 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2524_1_414 P u) ec91734_2524_1_50) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91734_2524_1_414 P u) ec91734_2524_1_50 (@Eq.refl.{1} Bool Bool.true)).2

@[reducible] noncomputable def ec91734_2524_1_457 :
    Nat :=
  Nat.add ec91734_2524_1_276 ec91734_2524_1_377

@[reducible] noncomputable def ec91734_2524_1_458 :
    Nat :=
  Nat.add ec91734_2524_1_383 ec91734_2524_1_266

theorem ec91734_2524_1_460 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425

theorem ec91734_2524_1_461 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425 ec91734_2524_1_148 ec91734_2524_1_425 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425

theorem ec91734_2524_1_462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425

theorem ec91734_2524_1_464 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425

theorem ec91734_2524_1_465 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_463 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_463 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_463 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_2524_1_463

theorem ec91734_2524_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2524_1_463

theorem ec91734_2524_1_468 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_463 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_463 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2524_1_463

theorem ec91734_2524_1_469 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_463 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_2524_1_463

theorem ec91734_2524_1_470 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_463 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_463 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_2524_1_463

theorem ec91734_2524_1_471 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449

theorem ec91734_2524_1_473 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449

theorem ec91734_2524_1_474 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446 ec91734_2524_1_85 ec91734_2524_1_446 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446

theorem ec91734_2524_1_475 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446

theorem ec91734_2524_1_476 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449 ec91734_2524_1_80 ec91734_2524_1_449 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449

theorem ec91734_2524_1_477 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446

theorem ec91734_2524_1_478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446

theorem ec91734_2524_1_479 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449

theorem ec91734_2524_1_482 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_480 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_480 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_2524_1_480

theorem ec91734_2524_1_483 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2524_1_481

theorem ec91734_2524_1_484 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_480 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_2524_1_480

theorem ec91734_2524_1_485 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_481 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_481 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_2524_1_481

theorem ec91734_2524_1_486 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2524_1_480

theorem ec91734_2524_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P)

theorem ec91734_2524_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_76 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P)

theorem ec91734_2524_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3474024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3474024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3474024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_76 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P)

theorem ec91734_2524_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P) ec91734_2524_1_76 (ec91734_2524_1_453 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P)

theorem ec91734_2524_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_490 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_490 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2524_1_490 P)

theorem ec91734_2524_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_490 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_490 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_490 P)

theorem ec91734_2524_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_490 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_490 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2524_1_490 P)

theorem ec91734_2524_1_498 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 ec91734_2524_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 ec91734_2524_1_459 d t :=
  ec91734_2524_1_118 ec91734_2524_1_459

theorem ec91734_2524_1_499 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 ec91734_2524_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 ec91734_2524_1_459) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_81 d) :=
  ec91734_2524_1_130 ec91734_2524_1_459

theorem ec91734_2524_1_500 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 ec91734_2524_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 ec91734_2524_1_459) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_81 d) :=
  ec91734_2524_1_133 ec91734_2524_1_459

theorem ec91734_2524_1_501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 ec91734_2524_1_459 ec91734_2524_1_81 ec91734_2524_1_459 :=
  ec91734_2524_1_144 ec91734_2524_1_459

theorem ec91734_2524_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_491 P u) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_491 P u) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_2524_1_491 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91734_2524_1_491 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_491 P u) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_491 P u) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_2524_1_491 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91734_2524_1_491 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2524_1_491 P u) → @LE.le.{0} Real Real.instLE (ec91734_2524_1_491 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2524_1_491 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2524_1_491 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

theorem ec91734_2524_1_504 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2524_1_503

theorem ec91734_2524_1_505 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_503 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec91734_2524_1_503

@[reducible] noncomputable def ec91734_2524_1_507 :
    Nat :=
  Nat.add ec91734_2524_1_381 ec91734_2524_1_349

theorem ec91734_2524_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_472 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_472 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_81 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_130 (ec91734_2524_1_472 P)

theorem ec91734_2524_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec91734_2524_1_338 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2524_1_338 P)).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2.2

theorem ec91734_2524_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_472 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_472 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_118 (ec91734_2524_1_472 P)

theorem ec91734_2524_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_472 P) ec91734_2524_1_81 (ec91734_2524_1_472 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_144 (ec91734_2524_1_472 P)

theorem ec91734_2524_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_472 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_472 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_81 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_133 (ec91734_2524_1_472 P)

@[reducible] noncomputable def ec91734_2524_1_515 :
    Nat :=
  Nat.add ec91734_2524_1_361 ec91734_2524_1_379

theorem ec91734_2524_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_509 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_509 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_509 P)

theorem ec91734_2524_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_509 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_509 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2524_1_509 P)

theorem ec91734_2524_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2524_1_518 P u))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2524_1_518 P u))) (ec91734_2524_1_518 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2524_1_518 P u)

@[reducible] noncomputable def ec91734_2524_1_523 :
    Nat :=
  Nat.add ec91734_2524_1_397 ec91734_2524_1_365

theorem ec91734_2524_1_525 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2524_1_59) ec91734_2524_1_191 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec91734_2524_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91734_2524_1_59)) (Nat.mul n ec91734_2524_1_191) :=
  ec91734_2524_1_466 ec91734_2524_1_59 ec91734_2524_1_191

theorem ec91734_2524_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P) ec91734_2524_1_78 (ec91734_2524_1_506 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P)

theorem ec91734_2524_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P)

theorem ec91734_2524_1_529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_78 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P)

@[reducible] noncomputable def ec91734_2524_1_530 :
    Nat :=
  ec91734_2524_1_6 ec91734_2524_1_523

theorem ec91734_2524_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 106119299584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 106119299584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 106119299584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_78 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P)

theorem ec91734_2524_1_532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_527 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_527 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_527 P)

theorem ec91734_2524_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_84 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P)

theorem ec91734_2524_1_534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_84 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P)

theorem ec91734_2524_1_535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_527 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_527 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2524_1_527 P)

theorem ec91734_2524_1_536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_527 P)

theorem ec91734_2524_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 824600584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 824600584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 824600584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P)

theorem ec91734_2524_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_527 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2524_1_527 P)

theorem ec91734_2524_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P) ec91734_2524_1_84 (ec91734_2524_1_508 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P)

@[reducible] noncomputable def ec91734_2524_1_542 :
    Nat :=
  Nat.add ec91734_2524_1_348 ec91734_2524_1_442

@[reducible] noncomputable def ec91734_2524_1_543 :
    Nat :=
  Nat.add ec91734_2524_1_392 ec91734_2524_1_386

@[reducible] noncomputable def ec91734_2524_1_544 :
    Nat :=
  Nat.add ec91734_2524_1_410 ec91734_2524_1_378

theorem ec91734_2524_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1619764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1619764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1619764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_73 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P)

theorem ec91734_2524_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P) ec91734_2524_1_73 (ec91734_2524_1_522 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P)

theorem ec91734_2524_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1619764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1619764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1619764) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P)

theorem ec91734_2524_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1619764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1619764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1619764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_73 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P)

theorem ec91734_2524_1_550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_547 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_547 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_547 P)

@[reducible] noncomputable def ec91734_2524_1_551 :
    Nat :=
  ec91734_2524_1_8 ec91734_2524_1_543

@[reducible] noncomputable def ec91734_2524_1_552 :
    Nat :=
  ec91734_2524_1_25 ec91734_2524_1_542

theorem ec91734_2524_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_547 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_547 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2524_1_547 P)

@[reducible] noncomputable def ec91734_2524_1_554 :
    Nat :=
  Nat.add ec91734_2524_1_380 ec91734_2524_1_432

@[reducible] noncomputable def ec91734_2524_1_555 :
    Nat :=
  Nat.add ec91734_2524_1_387 ec91734_2524_1_419

@[reducible] noncomputable def ec91734_2524_1_557 :
    Nat :=
  ec91734_2524_1_6 ec91734_2524_1_554

@[reducible] noncomputable def ec91734_2524_1_558 :
    Nat :=
  ec91734_2524_1_25 ec91734_2524_1_555

@[reducible] noncomputable def ec91734_2524_1_561 :
    Nat :=
  Nat.add ec91734_2524_1_409 ec91734_2524_1_433

@[reducible] noncomputable def ec91734_2524_1_562 :
    Nat :=
  Nat.add ec91734_2524_1_376 ec91734_2524_1_454

theorem ec91734_2524_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_527 P) ec91734_2524_1_59 ec91734_2524_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_527 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91734_2524_1_59) (Nat.mul n ec91734_2524_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_539 P ec91734_2524_1_59 ec91734_2524_1_155

@[reducible] noncomputable def ec91734_2524_1_564 :
    Nat :=
  Nat.add ec91734_2524_1_418 ec91734_2524_1_441

@[reducible] noncomputable def ec91734_2524_1_565 :
    Nat :=
  Nat.add ec91734_2524_1_451 ec91734_2524_1_406

@[reducible] noncomputable def ec91734_2524_1_566 :
    Nat :=
  ec91734_2524_1_25 ec91734_2524_1_564

@[reducible] noncomputable def ec91734_2524_1_567 :
    Nat :=
  ec91734_2524_1_6 ec91734_2524_1_565

theorem ec91734_2524_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16525320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16525320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16525320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_123 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P)

theorem ec91734_2524_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16525320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16525320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16525320) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P)

@[reducible] noncomputable def ec91734_2524_1_571 :
    Nat :=
  Nat.add ec91734_2524_1_515 ec91734_2524_1_356

theorem ec91734_2524_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P) ec91734_2524_1_123 (ec91734_2524_1_560 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P)

theorem ec91734_2524_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16525320) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16525320) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16525320) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_123 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P)

theorem ec91734_2524_1_574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_570 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_570 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2524_1_570 P)

theorem ec91734_2524_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_570 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_570 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_570 P)

theorem ec91734_2524_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_570 P)

@[reducible] noncomputable def ec91734_2524_1_577 :
    Nat :=
  Nat.add ec91734_2524_1_371 ec91734_2524_1_507

theorem ec91734_2524_1_578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_570 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_570 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_570 P)

theorem ec91734_2524_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2524_1_570 P)

@[reducible] noncomputable def ec91734_2524_1_580 :
    Nat :=
  ec91734_2524_1_6 ec91734_2524_1_571

@[reducible] noncomputable def ec91734_2524_1_581 :
    Nat :=
  Nat.add ec91734_2524_1_354 ec91734_2524_1_544

theorem ec91734_2524_1_582 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360 ec91734_2524_1_48 ec91734_2524_1_287 :=
  ec91734_2524_1_399 ec91734_2524_1_48 ec91734_2524_1_28 ec91734_2524_1_287 ec91734_2524_1_402

@[reducible] noncomputable def ec91734_2524_1_583 :
    Nat :=
  ec91734_2524_1_6 ec91734_2524_1_581

theorem ec91734_2524_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_382 P) ec91734_2524_1_36 (ec91734_2524_1_293 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_428 P ec91734_2524_1_36 (ec91734_2524_1_86 P) (ec91734_2524_1_293 P) (ec91734_2524_1_422 P)

theorem ec91734_2524_1_585 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384 ec91734_2524_1_26 ec91734_2524_1_167 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384 ec91734_2524_1_26 ec91734_2524_1_289 ec91734_2524_1_167 ec91734_2524_1_430

theorem ec91734_2524_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P) ec91734_2524_1_24 ec91734_2524_1_203 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P) ec91734_2524_1_24 (ec91734_2524_1_298 P) ec91734_2524_1_203 (ec91734_2524_1_438 P)

theorem ec91734_2524_1_587 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403 ec91734_2524_1_3 ec91734_2524_1_178 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403 ec91734_2524_1_3 ec91734_2524_1_311 ec91734_2524_1_178 ec91734_2524_1_444

@[reducible] noncomputable def ec91734_2524_1_588 :
    Nat :=
  Nat.add ec91734_2524_1_561 ec91734_2524_1_450

@[reducible] noncomputable def ec91734_2524_1_589 :
    Nat :=
  ec91734_2524_1_6 ec91734_2524_1_588

theorem ec91734_2524_1_591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425 ec91734_2524_1_69 ec91734_2524_1_366 :=
  ec91734_2524_1_462 ec91734_2524_1_69 ec91734_2524_1_31 ec91734_2524_1_366 ec91734_2524_1_461

theorem ec91734_2524_1_593 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446 ec91734_2524_1_44 ec91734_2524_1_286 :=
  ec91734_2524_1_477 ec91734_2524_1_44 ec91734_2524_1_289 ec91734_2524_1_286 ec91734_2524_1_474

theorem ec91734_2524_1_594 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449 ec91734_2524_1_43 ec91734_2524_1_385 :=
  ec91734_2524_1_471 ec91734_2524_1_43 ec91734_2524_1_28 ec91734_2524_1_385 ec91734_2524_1_476

theorem ec91734_2524_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P) ec91734_2524_1_41 (ec91734_2524_1_389 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_487 P ec91734_2524_1_41 (ec91734_2524_1_34 P) (ec91734_2524_1_389 P) (ec91734_2524_1_492 P)

theorem ec91734_2524_1_596 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360 ec91734_2524_1_16 ec91734_2524_1_175 :=
  ec91734_2524_1_399 ec91734_2524_1_16 ec91734_2524_1_29 ec91734_2524_1_175 ec91734_2524_1_582

theorem ec91734_2524_1_597 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 ec91734_2524_1_459 ec91734_2524_1_36 ec91734_2524_1_416 :=
  ec91734_2524_1_498 ec91734_2524_1_36 ec91734_2524_1_31 ec91734_2524_1_416 ec91734_2524_1_501

@[reducible] noncomputable def ec91734_2524_1_598 :
    Nat :=
  Nat.add ec91734_2524_1_558 ec91734_2524_1_577

theorem ec91734_2524_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_382 P) ec91734_2524_1_18 ec91734_2524_1_183 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_428 P ec91734_2524_1_18 (ec91734_2524_1_34 P) ec91734_2524_1_183 (ec91734_2524_1_584 P)

@[reducible] noncomputable def ec91734_2524_1_601 :
    Nat :=
  Nat.add ec91734_2524_1_557 ec91734_2524_1_580

theorem ec91734_2524_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_472 P) ec91734_2524_1_36 ec91734_2524_1_416 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_512 P ec91734_2524_1_36 (ec91734_2524_1_86 P) ec91734_2524_1_416 (ec91734_2524_1_513 P)

@[reducible] noncomputable def ec91734_2524_1_604 :
    Nat :=
  Nat.add ec91734_2524_1_566 ec91734_2524_1_567

@[reducible] noncomputable def ec91734_2524_1_605 :
    Nat :=
  Nat.add ec91734_2524_1_552 ec91734_2524_1_583

theorem ec91734_2524_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P) ec91734_2524_1_54 (ec91734_2524_1_390 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_528 P ec91734_2524_1_54 (ec91734_2524_1_285 P) (ec91734_2524_1_390 P) (ec91734_2524_1_526 P)

theorem ec91734_2524_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P) ec91734_2524_1_49 (ec91734_2524_1_393 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_538 P ec91734_2524_1_49 (ec91734_2524_1_285 P) (ec91734_2524_1_393 P) (ec91734_2524_1_540 P)

theorem ec91734_2524_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91734_2524_1_491 P u) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ (ec91734_2524_1_502 P u).1 ((ec91734_2524_1_456 P u).1 (ec91734_2524_1_415 P u)) (ec91734_2524_1_511 P)

theorem ec91734_2524_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P) ec91734_2524_1_39 (ec91734_2524_1_388 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_548 P ec91734_2524_1_39 (ec91734_2524_1_310 P) (ec91734_2524_1_388 P) (ec91734_2524_1_546 P)

theorem ec91734_2524_1_613 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446 ec91734_2524_1_12 ec91734_2524_1_170 :=
  ec91734_2524_1_477 ec91734_2524_1_12 ec91734_2524_1_27 ec91734_2524_1_170 ec91734_2524_1_593

theorem ec91734_2524_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425 ec91734_2524_1_35 ec91734_2524_1_288 :=
  ec91734_2524_1_462 ec91734_2524_1_35 ec91734_2524_1_29 ec91734_2524_1_288 ec91734_2524_1_591

theorem ec91734_2524_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u)

theorem ec91734_2524_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_162 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u)

theorem ec91734_2524_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_162 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u)

theorem ec91734_2524_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_162 (ec91734_2524_1_612 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u)

theorem ec91734_2524_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_617 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_617 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_617 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2524_1_617 P u)

theorem ec91734_2524_1_621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_617 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_617 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_617 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_617 P u)

theorem ec91734_2524_1_622 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449 ec91734_2524_1_22 ec91734_2524_1_181 :=
  ec91734_2524_1_471 ec91734_2524_1_22 ec91734_2524_1_289 ec91734_2524_1_181 ec91734_2524_1_594

@[reducible] noncomputable def ec91734_2524_1_624 :
    Nat :=
  Nat.add ec91734_2524_1_530 ec91734_2524_1_601

theorem ec91734_2524_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P) ec91734_2524_1_15 (ec91734_2524_1_331 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_487 P ec91734_2524_1_15 ec91734_2524_1_59 (ec91734_2524_1_331 P) (ec91734_2524_1_595 P)

@[reducible] noncomputable def ec91734_2524_1_626 :
    Nat :=
  Nat.add ec91734_2524_1_551 ec91734_2524_1_604

theorem ec91734_2524_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P) ec91734_2524_1_89 ec91734_2524_1_455 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_569 P ec91734_2524_1_89 (ec91734_2524_1_310 P) ec91734_2524_1_455 (ec91734_2524_1_572 P)

theorem ec91734_2524_1_628 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 ec91734_2524_1_459 ec91734_2524_1_18 ec91734_2524_1_183 :=
  ec91734_2524_1_498 ec91734_2524_1_18 ec91734_2524_1_332 ec91734_2524_1_183 ec91734_2524_1_597

theorem ec91734_2524_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec91734_2524_1_81 (ec91734_2524_1_472 P) ec91734_2524_1_18 ec91734_2524_1_183 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_512 P ec91734_2524_1_18 ec91734_2524_1_332 ec91734_2524_1_183 (ec91734_2524_1_603 P)

theorem ec91734_2524_1_630 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425 ec91734_2524_1_23 ec91734_2524_1_169 :=
  ec91734_2524_1_462 ec91734_2524_1_23 ec91734_2524_1_27 ec91734_2524_1_169 ec91734_2524_1_614

theorem ec91734_2524_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P) ec91734_2524_1_9 ec91734_2524_1_173 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_528 P ec91734_2524_1_9 (ec91734_2524_1_297 P) ec91734_2524_1_173 (ec91734_2524_1_608 P)

theorem ec91734_2524_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P) ec91734_2524_1_11 ec91734_2524_1_194 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_538 P ec91734_2524_1_11 (ec91734_2524_1_298 P) ec91734_2524_1_194 (ec91734_2524_1_609 P)

@[reducible] noncomputable def ec91734_2524_1_634 :
    Nat :=
  Nat.add ec91734_2524_1_589 ec91734_2524_1_605

theorem ec91734_2524_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P) ec91734_2524_1_7 ec91734_2524_1_164 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_548 P ec91734_2524_1_7 (ec91734_2524_1_297 P) ec91734_2524_1_164 (ec91734_2524_1_611 P)

theorem ec91734_2524_1_637 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2524_1_59) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_148 (nat_lit 1)) :=
  ec91734_2524_1_464 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec91734_2524_1_630

theorem ec91734_2524_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P)) ec91734_2524_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_78 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_529 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106119299584)) (ec91734_2524_1_632 P)

theorem ec91734_2524_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P) ec91734_2524_1_47 ec91734_2524_1_307 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_569 P ec91734_2524_1_47 ec91734_2524_1_289 ec91734_2524_1_307 (ec91734_2524_1_627 P)

@[reducible] noncomputable def ec91734_2524_1_643 :
    Nat :=
  Nat.add ec91734_2524_1_598 ec91734_2524_1_626

theorem ec91734_2524_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_312 (ec91734_2524_1_644 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u)

theorem ec91734_2524_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73049106531889824415282800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73049106531889824415282800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73049106531889824415282800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_312 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u)

theorem ec91734_2524_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73049106531889824415282800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73049106531889824415282800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73049106531889824415282800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_312 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u)

theorem ec91734_2524_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73049106531889824415282800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73049106531889824415282800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73049106531889824415282800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u)

theorem ec91734_2524_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2524_1_648 P u)

theorem ec91734_2524_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2524_1_648 P u)

theorem ec91734_2524_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2524_1_648 P u)

theorem ec91734_2524_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2524_1_648 P u)

theorem ec91734_2524_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_648 P u)

theorem ec91734_2524_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_648 P u)

theorem ec91734_2524_1_656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_648 P u)

theorem ec91734_2524_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2524_1_648 P u)

theorem ec91734_2524_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P) ec91734_2524_1_10 ec91734_2524_1_193 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_569 P ec91734_2524_1_10 ec91734_2524_1_99 ec91734_2524_1_193 (ec91734_2524_1_641 P)

@[reducible] noncomputable def ec91734_2524_1_659 :
    Nat :=
  Nat.add ec91734_2524_1_624 ec91734_2524_1_634

theorem ec91734_2524_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P)) ec91734_2524_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_123 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_573 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16525320)) (ec91734_2524_1_658 P)

theorem ec91734_2524_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_145 (ec91734_2524_1_606 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_615 P u ec91734_2524_1_145 (ec91734_2524_1_336 u) (ec91734_2524_1_606 P u) (ec91734_2524_1_619 P u)

theorem ec91734_2524_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_79 (ec91734_2524_1_602 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_615 P u ec91734_2524_1_79 u (ec91734_2524_1_602 P u) (ec91734_2524_1_661 P u)

theorem ec91734_2524_1_663 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2524_1_311 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec91734_2524_1_45 ec91734_2524_1_403 (Nat.add ec91734_2524_1_206 ec91734_2524_1_279) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2524_1_311 (nat_lit 0) (ec91734_2524_1_58 ec91734_2524_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec91734_2524_1_447) (ec91734_2524_1_448 ec91734_2524_1_3 ec91734_2524_1_311 ec91734_2524_1_178 ec91734_2524_1_444) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_2524_1_447 ec91734_2524_1_206 ec91734_2524_1_279 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_2524_1_447 ec91734_2524_1_126 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2524_1_447 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2524_1_59 (nat_lit 0) ec91734_2524_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec91734_2524_1_447) (ec91734_2524_1_445 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_2524_1_587) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_2524_1_447 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec91734_2524_1_59) ec91734_2524_1_311 ec91734_2524_1_125 ec91734_2524_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91734_2524_1_447 ec91734_2524_1_59 ec91734_2524_1_74 (nat_lit 1000000) (ec91734_2524_1_448 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec91734_2524_1_587)) (ec91734_2524_1_445 ec91734_2524_1_3 ec91734_2524_1_311 ec91734_2524_1_178 ec91734_2524_1_444) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91734_2524_1_311 ec91734_2524_1_59 Bool.false (nat_lit 1000000) (nat_lit 0) ec91734_2524_1_300)))

theorem ec91734_2524_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_303 (ec91734_2524_1_642 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_303 (ec91734_2524_1_255 P u) (ec91734_2524_1_642 P u) (ec91734_2524_1_645 P u)

theorem ec91734_2524_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_38 (ec91734_2524_1_590 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_615 P u ec91734_2524_1_38 (ec91734_2524_1_358 u) (ec91734_2524_1_590 P u) (ec91734_2524_1_662 P u)

theorem ec91734_2524_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_17 (ec91734_2524_1_541 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_615 P u ec91734_2524_1_17 (ec91734_2524_1_518 P u) (ec91734_2524_1_541 P u) (ec91734_2524_1_665 P u)

theorem ec91734_2524_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_294 (ec91734_2524_1_640 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_294 (ec91734_2524_1_298 P) (ec91734_2524_1_640 P u) (ec91734_2524_1_664 P u)

theorem ec91734_2524_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_281 (ec91734_2524_1_638 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_281 (ec91734_2524_1_77 P) (ec91734_2524_1_638 P u) (ec91734_2524_1_667 P u)

theorem ec91734_2524_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_270 (ec91734_2524_1_635 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_270 (ec91734_2524_1_325 P) (ec91734_2524_1_635 P u) (ec91734_2524_1_668 P u)

theorem ec91734_2524_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_258 (ec91734_2524_1_631 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_258 (ec91734_2524_1_2 u) (ec91734_2524_1_631 P u) (ec91734_2524_1_669 P u)

theorem ec91734_2524_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_241 (ec91734_2524_1_623 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_241 (ec91734_2524_1_413 P u) (ec91734_2524_1_623 P u) (ec91734_2524_1_670 P u)

theorem ec91734_2524_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2524_1_423 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_312 ec91734_2524_1_177) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_647 P u ec91734_2524_1_177 (ec91734_2524_1_423 P u) (ec91734_2524_1_607 P u) (ec91734_2524_1_671 P u)

theorem ec91734_2524_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_177 (ec91734_2524_1_607 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_177 (ec91734_2524_1_423 P u) (ec91734_2524_1_607 P u) (ec91734_2524_1_671 P u)

theorem ec91734_2524_1_674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_136 (ec91734_2524_1_600 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_136 (ec91734_2524_1_32 P) (ec91734_2524_1_600 P u) (ec91734_2524_1_673 P u)

theorem ec91734_2524_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_70 (ec91734_2524_1_592 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_70 ec91734_2524_1_289 (ec91734_2524_1_592 P u) (ec91734_2524_1_674 P u)

theorem ec91734_2524_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_40 (ec91734_2524_1_559 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_40 (ec91734_2524_1_496 P u) (ec91734_2524_1_559 P u) (ec91734_2524_1_675 P u)

theorem ec91734_2524_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u) ec91734_2524_1_4 ec91734_2524_1_187 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_649 P u ec91734_2524_1_4 (ec91734_2524_1_521 P u) ec91734_2524_1_187 (ec91734_2524_1_676 P u)

theorem ec91734_2524_1_678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73049106531889824415282800) ec91734_2524_1_312 (ec91734_2524_1_644 P u)) ec91734_2524_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_312 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_646 P u (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73049106531889824415282800)) (ec91734_2524_1_677 P u)

theorem ec91734_2524_1_679 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_463 (Nat.add ec91734_2524_1_370 ec91734_2524_1_562) (Bool.or Bool.true Bool.true) :=
  ec91734_2524_1_465 ec91734_2524_1_370 ec91734_2524_1_562 Bool.true Bool.true (ec91734_2524_1_470 ec91734_2524_1_353 Bool.true (nat_lit 38399) (ec91734_2524_1_468 ec91734_2524_1_113 ec91734_2524_1_57 ec91734_2524_1_234 ec91734_2524_1_259 (ec91734_2524_1_525 (nat_lit 69) ec91734_2524_1_637) (ec91734_2524_1_469 ec91734_2524_1_27 ec91734_2524_1_216 (nat_lit 100) (ec91734_2524_1_460 ec91734_2524_1_23 ec91734_2524_1_27 ec91734_2524_1_169 ec91734_2524_1_614)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec91734_2524_1_85 ec91734_2524_1_446 (Nat.add ec91734_2524_1_335 ec91734_2524_1_345) ec91734_2524_1_113 ec91734_2524_1_57 (Nat.mul (nat_lit 69) ec91734_2524_1_150) (Nat.mul (nat_lit 100) ec91734_2524_1_174) (ec91734_2524_1_485 ec91734_2524_1_59 ec91734_2524_1_150 (nat_lit 69) (ec91734_2524_1_475 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec91734_2524_1_613)) (ec91734_2524_1_483 ec91734_2524_1_27 ec91734_2524_1_174 (nat_lit 100) (ec91734_2524_1_478 ec91734_2524_1_12 ec91734_2524_1_27 ec91734_2524_1_170 ec91734_2524_1_593)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_2524_1_481 ec91734_2524_1_335 ec91734_2524_1_345 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2524_1_481 ec91734_2524_1_113 ec91734_2524_1_301 ec91734_2524_1_168 ec91734_2524_1_252 (ec91734_2524_1_483 ec91734_2524_1_59 ec91734_2524_1_120 (nat_lit 69) (ec91734_2524_1_478 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec91734_2524_1_613)) (ec91734_2524_1_485 ec91734_2524_1_289 ec91734_2524_1_242 (nat_lit 100) (ec91734_2524_1_475 ec91734_2524_1_44 ec91734_2524_1_289 ec91734_2524_1_286 ec91734_2524_1_474)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_2524_1_481 ec91734_2524_1_320 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_2524_1_481 ec91734_2524_1_289 ec91734_2524_1_27 ec91734_2524_1_222 ec91734_2524_1_195 (ec91734_2524_1_478 ec91734_2524_1_44 ec91734_2524_1_289 ec91734_2524_1_286 ec91734_2524_1_474) (ec91734_2524_1_475 ec91734_2524_1_12 ec91734_2524_1_27 ec91734_2524_1_170 ec91734_2524_1_593) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec91734_2524_1_465 ec91734_2524_1_376 ec91734_2524_1_454 Bool.true Bool.false (ec91734_2524_1_470 ec91734_2524_1_364 Bool.true (nat_lit 99) (ec91734_2524_1_468 ec91734_2524_1_106 ec91734_2524_1_56 ec91734_2524_1_229 ec91734_2524_1_273 (ec91734_2524_1_525 (nat_lit 61479) ec91734_2524_1_637) (ec91734_2524_1_469 ec91734_2524_1_29 ec91734_2524_1_251 (nat_lit 6400) (ec91734_2524_1_460 ec91734_2524_1_35 ec91734_2524_1_29 ec91734_2524_1_288 ec91734_2524_1_591)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec91734_2524_1_87 ec91734_2524_1_360 (Nat.add ec91734_2524_1_359 ec91734_2524_1_357) ec91734_2524_1_106 ec91734_2524_1_56 (Nat.mul (nat_lit 61479) ec91734_2524_1_124) (Nat.mul (nat_lit 6400) ec91734_2524_1_179) (ec91734_2524_1_404 ec91734_2524_1_59 ec91734_2524_1_124 (nat_lit 61479) (ec91734_2524_1_401 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec91734_2524_1_596)) (ec91734_2524_1_407 ec91734_2524_1_29 ec91734_2524_1_179 (nat_lit 6400) (ec91734_2524_1_400 ec91734_2524_1_16 ec91734_2524_1_29 ec91734_2524_1_175 ec91734_2524_1_582)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_2524_1_398 ec91734_2524_1_359 ec91734_2524_1_357 Bool.true Bool.false (ec91734_2524_1_405 ec91734_2524_1_334 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2524_1_398 ec91734_2524_1_105 ec91734_2524_1_64 ec91734_2524_1_205 ec91734_2524_1_265 (ec91734_2524_1_407 ec91734_2524_1_59 ec91734_2524_1_128 (nat_lit 20493) (ec91734_2524_1_400 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec91734_2524_1_596)) (ec91734_2524_1_404 ec91734_2524_1_28 ec91734_2524_1_217 (nat_lit 12800) (ec91734_2524_1_401 ec91734_2524_1_48 ec91734_2524_1_28 ec91734_2524_1_287 ec91734_2524_1_402)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec91734_2524_1_80 ec91734_2524_1_449 (Nat.add ec91734_2524_1_341 ec91734_2524_1_372) ec91734_2524_1_105 ec91734_2524_1_64 (Nat.mul (nat_lit 20493) ec91734_2524_1_132) (Nat.mul (nat_lit 12800) ec91734_2524_1_219) (ec91734_2524_1_484 ec91734_2524_1_59 ec91734_2524_1_132 (nat_lit 20493) (ec91734_2524_1_473 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec91734_2524_1_622)) (ec91734_2524_1_486 ec91734_2524_1_28 ec91734_2524_1_219 (nat_lit 12800) (ec91734_2524_1_479 ec91734_2524_1_43 ec91734_2524_1_28 ec91734_2524_1_385 ec91734_2524_1_476)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_2524_1_480 ec91734_2524_1_341 ec91734_2524_1_372 Bool.true Bool.false (ec91734_2524_1_482 ec91734_2524_1_317 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2524_1_480 ec91734_2524_1_113 ec91734_2524_1_301 ec91734_2524_1_176 ec91734_2524_1_224 (ec91734_2524_1_486 ec91734_2524_1_59 ec91734_2524_1_151 (nat_lit 69) (ec91734_2524_1_479 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec91734_2524_1_622)) (ec91734_2524_1_484 ec91734_2524_1_289 ec91734_2524_1_166 (nat_lit 100) (ec91734_2524_1_473 ec91734_2524_1_22 ec91734_2524_1_289 ec91734_2524_1_181 ec91734_2524_1_594)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec91734_2524_1_482 ec91734_2524_1_350 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec91734_2524_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91734_2524_1_289) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91734_2524_1_28) ec91734_2524_1_221 ec91734_2524_1_254 (ec91734_2524_1_486 ec91734_2524_1_289 ec91734_2524_1_185 (nat_lit 594) (ec91734_2524_1_479 ec91734_2524_1_22 ec91734_2524_1_289 ec91734_2524_1_181 ec91734_2524_1_594)) (ec91734_2524_1_484 ec91734_2524_1_28 ec91734_2524_1_228 (nat_lit 256) (ec91734_2524_1_473 ec91734_2524_1_43 ec91734_2524_1_28 ec91734_2524_1_385 ec91734_2524_1_476)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec91734_2524_1_405 ec91734_2524_1_329 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_2524_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec91734_2524_1_28) ec91734_2524_1_29 ec91734_2524_1_262 ec91734_2524_1_196 (ec91734_2524_1_407 ec91734_2524_1_28 ec91734_2524_1_215 (nat_lit 6) (ec91734_2524_1_400 ec91734_2524_1_48 ec91734_2524_1_28 ec91734_2524_1_287 ec91734_2524_1_402)) (ec91734_2524_1_401 ec91734_2524_1_16 ec91734_2524_1_29 ec91734_2524_1_175 ec91734_2524_1_582) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec91734_2524_1_470 ec91734_2524_1_452 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_2524_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91734_2524_1_60 ec91734_2524_1_29) ec91734_2524_1_31 ec91734_2524_1_362 ec91734_2524_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec91734_2524_1_463 ec91734_2524_1_60 ec91734_2524_1_29 ec91734_2524_1_256 ec91734_2524_1_249 (ec91734_2524_1_466 ec91734_2524_1_27 ec91734_2524_1_236 (nat_lit 6) (ec91734_2524_1_464 ec91734_2524_1_23 ec91734_2524_1_27 ec91734_2524_1_169 ec91734_2524_1_614)) (ec91734_2524_1_464 ec91734_2524_1_35 ec91734_2524_1_29 ec91734_2524_1_288 ec91734_2524_1_591)) (ec91734_2524_1_460 ec91734_2524_1_69 ec91734_2524_1_31 ec91734_2524_1_366 ec91734_2524_1_461) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

theorem ec91734_2524_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (ec91734_2524_1_33 u ec91734_2524_1_299) ec91734_2524_1_544 → @LE.le.{0} Real Real.instLE (ec91734_2524_1_521 P u) (ec91734_2524_1_33 u ec91734_2524_1_299) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_354 ec91734_2524_1_544) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_653 P u (ec91734_2524_1_521 P u) (ec91734_2524_1_33 u ec91734_2524_1_299) ec91734_2524_1_354 ec91734_2524_1_544 (ec91734_2524_1_647 P u ec91734_2524_1_4 (ec91734_2524_1_521 P u) ec91734_2524_1_187 (ec91734_2524_1_676 P u))

theorem ec91734_2524_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec91734_2524_1_59) (Nat.mul (nat_lit 70) ec91734_2524_1_333) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_657 P u ec91734_2524_1_59 ec91734_2524_1_333 (nat_lit 70) (ec91734_2524_1_678 P u)

theorem ec91734_2524_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91734_2524_1_59)) (Nat.mul (nat_lit 18446744073709551616) ec91734_2524_1_328) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_656 P u ec91734_2524_1_59 ec91734_2524_1_328 (nat_lit 18446744073709551616) (ec91734_2524_1_647 P u (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73049106531889824415282800)) (ec91734_2524_1_677 P u))

theorem ec91734_2524_1_683 :
    @LT.lt.{0} Real Real.instLT ec91734_2524_1_111 ec91734_2524_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec91734_2524_1_148 ec91734_2524_1_425 (Nat.add ec91734_2524_1_370 ec91734_2524_1_562) ec91734_2524_1_111 ec91734_2524_1_65 (Nat.mul (nat_lit 3519) ec91734_2524_1_161) (Nat.mul (nat_lit 256) ec91734_2524_1_269) (ec91734_2524_1_469 ec91734_2524_1_59 ec91734_2524_1_161 (nat_lit 3519) (ec91734_2524_1_460 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec91734_2524_1_630)) (ec91734_2524_1_466 ec91734_2524_1_31 ec91734_2524_1_269 (nat_lit 256) (ec91734_2524_1_464 ec91734_2524_1_69 ec91734_2524_1_31 ec91734_2524_1_366 ec91734_2524_1_461)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec91734_2524_1_679

theorem ec91734_2524_1_684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2524_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add (nat_lit 0) ec91734_2524_1_333) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_655 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2524_1_59 (nat_lit 0) ec91734_2524_1_333 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2524_1_648 P u)) (ec91734_2524_1_678 P u)

theorem ec91734_2524_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add (nat_lit 0) ec91734_2524_1_333) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_684 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec91734_2524_1_686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (ec91734_2524_1_305 P) ec91734_2524_1_442 → @LT.lt.{0} Real Real.instLT ec91734_2524_1_116 (ec91734_2524_1_305 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_348 ec91734_2524_1_442) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_655 P u ec91734_2524_1_116 (ec91734_2524_1_305 P) ec91734_2524_1_348 ec91734_2524_1_442 (ec91734_2524_1_682 P u)

theorem ec91734_2524_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2524_1_255 P u) (ec91734_2524_1_33 u (ec91734_2524_1_77 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_561 ec91734_2524_1_450) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_650 P u (ec91734_2524_1_33 u (ec91734_2524_1_77 P)) (ec91734_2524_1_255 P u) ec91734_2524_1_561 ec91734_2524_1_450 (ec91734_2524_1_651 P u (ec91734_2524_1_2 u) (ec91734_2524_1_77 P) ec91734_2524_1_409 ec91734_2524_1_433 (ec91734_2524_1_647 P u ec91734_2524_1_258 (ec91734_2524_1_2 u) (ec91734_2524_1_631 P u) (ec91734_2524_1_669 P u)) (ec91734_2524_1_647 P u ec91734_2524_1_281 (ec91734_2524_1_77 P) (ec91734_2524_1_638 P u) (ec91734_2524_1_667 P u))) (ec91734_2524_1_646 P u ec91734_2524_1_303 (ec91734_2524_1_255 P u) (ec91734_2524_1_642 P u) (ec91734_2524_1_645 P u))

theorem ec91734_2524_1_689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.mul (Nat.succ (nat_lit 18262276632972456099839929)) ec91734_2524_1_351) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_652 P u ec91734_2524_1_351 Bool.true (nat_lit 18262276632972456099839929) (ec91734_2524_1_685 P u)

theorem ec91734_2524_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2524_1_423 P u) (ec91734_2524_1_325 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_387 ec91734_2524_1_419) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_653 P u (ec91734_2524_1_423 P u) (ec91734_2524_1_325 P) ec91734_2524_1_387 ec91734_2524_1_419 (ec91734_2524_1_672 P u) (ec91734_2524_1_646 P u ec91734_2524_1_270 (ec91734_2524_1_325 P) (ec91734_2524_1_635 P u) (ec91734_2524_1_668 P u))

theorem ec91734_2524_1_691 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_503 (Nat.add ec91734_2524_1_190 ec91734_2524_1_257) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2524_1_503 ec91734_2524_1_111 ec91734_2524_1_65 ec91734_2524_1_190 ec91734_2524_1_257 (ec91734_2524_1_504 ec91734_2524_1_59 ec91734_2524_1_141 (nat_lit 3519) (ec91734_2524_1_500 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec91734_2524_1_628)) (ec91734_2524_1_505 ec91734_2524_1_31 ec91734_2524_1_225 (nat_lit 256) (ec91734_2524_1_499 ec91734_2524_1_36 ec91734_2524_1_31 ec91734_2524_1_416 ec91734_2524_1_501)) ec91734_2524_1_683

theorem ec91734_2524_1_693 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_503 ec91734_2524_1_339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_503 (Nat.add ec91734_2524_1_327 ec91734_2524_1_339) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91734_2524_1_503 ec91734_2524_1_327 ec91734_2524_1_339 Bool.true Bool.false ec91734_2524_1_691

theorem ec91734_2524_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2524_1_77 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2524_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_380 ec91734_2524_1_432) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_650 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2524_1_32 P)) (ec91734_2524_1_77 P) ec91734_2524_1_380 ec91734_2524_1_432 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2524_1_648 P u) (ec91734_2524_1_32 P) ec91734_2524_1_380 (ec91734_2524_1_646 P u ec91734_2524_1_136 (ec91734_2524_1_32 P) (ec91734_2524_1_600 P u) (ec91734_2524_1_673 P u))) (ec91734_2524_1_646 P u ec91734_2524_1_281 (ec91734_2524_1_77 P) (ec91734_2524_1_638 P u) (ec91734_2524_1_667 P u))

theorem ec91734_2524_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_380 ec91734_2524_1_432) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_694 P u (ec91734_2524_1_30 P).1

theorem ec91734_2524_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_507 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_371 ec91734_2524_1_507) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_654 P u ec91734_2524_1_371 ec91734_2524_1_507 Bool.true Bool.true (ec91734_2524_1_689 P u)

theorem ec91734_2524_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2524_1_554) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_652 P u ec91734_2524_1_554 Bool.false (nat_lit 99) (ec91734_2524_1_695 P u)

theorem ec91734_2524_1_700 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec91734_2524_1_503 (Nat.add ec91734_2524_1_327 ec91734_2524_1_339) (Bool.or Bool.true Bool.false) :=
  ec91734_2524_1_693 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91734_2524_1_503 ec91734_2524_1_318 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91734_2524_1_503 ec91734_2524_1_31 ec91734_2524_1_332 ec91734_2524_1_244 ec91734_2524_1_184 (ec91734_2524_1_500 ec91734_2524_1_36 ec91734_2524_1_31 ec91734_2524_1_416 ec91734_2524_1_501) (ec91734_2524_1_499 ec91734_2524_1_18 ec91734_2524_1_332 ec91734_2524_1_183 ec91734_2524_1_597) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec91734_2524_1_311 Bool.false (nat_lit 1000000) (nat_lit 1) ec91734_2524_1_300)))

theorem ec91734_2524_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_580 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_557 ec91734_2524_1_580) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_654 P u ec91734_2524_1_557 ec91734_2524_1_580 Bool.false Bool.false (ec91734_2524_1_699 P u)

theorem ec91734_2524_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2524_1_423 P u) (ec91734_2524_1_413 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_392 ec91734_2524_1_386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_650 P u (ec91734_2524_1_413 P u) (ec91734_2524_1_423 P u) ec91734_2524_1_392 ec91734_2524_1_386 (ec91734_2524_1_647 P u ec91734_2524_1_241 (ec91734_2524_1_413 P u) (ec91734_2524_1_623 P u) (ec91734_2524_1_670 P u)) (ec91734_2524_1_646 P u ec91734_2524_1_177 (ec91734_2524_1_423 P u) (ec91734_2524_1_607 P u) (ec91734_2524_1_671 P u))

theorem ec91734_2524_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_392 ec91734_2524_1_386) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_704 P u (ec91734_2524_1_412 P u).2

theorem ec91734_2524_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT ec91734_2524_1_116 (ec91734_2524_1_305 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_348 ec91734_2524_1_442) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_686 P u (ec91734_2524_1_647 P u ec91734_2524_1_294 (ec91734_2524_1_298 P) (ec91734_2524_1_640 P u) (ec91734_2524_1_664 P u))

theorem ec91734_2524_1_707 :
    @LT.lt.{0} Real Real.instLT ec91734_2524_1_111 ec91734_2524_1_352 :=
  ec91734_2524_1_134 ec91734_2524_1_459 ec91734_2524_1_467 ec91734_2524_1_111 ec91734_2524_1_352 ec91734_2524_1_186 ec91734_2524_1_246 (ec91734_2524_1_505 ec91734_2524_1_59 ec91734_2524_1_142 (nat_lit 3519) (ec91734_2524_1_499 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec91734_2524_1_628)) (ec91734_2524_1_504 ec91734_2524_1_332 ec91734_2524_1_200 (nat_lit 256) (ec91734_2524_1_500 ec91734_2524_1_18 ec91734_2524_1_332 ec91734_2524_1_183 ec91734_2524_1_597)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec91734_2524_1_700

theorem ec91734_2524_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.mul (Nat.succ (nat_lit 999999)) ec91734_2524_1_543) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_652 P u ec91734_2524_1_543 Bool.false (nat_lit 999999) (ec91734_2524_1_705 P u)

theorem ec91734_2524_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2524_1_2 u) ec91734_2524_1_299) (Nat.add ec91734_2524_1_410 ec91734_2524_1_378) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2524_1_648 P u) (ec91734_2524_1_2 u) ec91734_2524_1_299 ec91734_2524_1_410 ec91734_2524_1_378 (ec91734_2524_1_646 P u ec91734_2524_1_258 (ec91734_2524_1_2 u) (ec91734_2524_1_631 P u) (ec91734_2524_1_669 P u)) (ec91734_2524_1_657 P u ec91734_2524_1_289 ec91734_2524_1_375 (nat_lit 1) (ec91734_2524_1_646 P u ec91734_2524_1_70 ec91734_2524_1_289 (ec91734_2524_1_592 P u) (ec91734_2524_1_674 P u)))

theorem ec91734_2524_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_509 P) (Nat.add ec91734_2524_1_190 ec91734_2524_1_223) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_509 P) ec91734_2524_1_111 ec91734_2524_1_352 ec91734_2524_1_190 ec91734_2524_1_223 (ec91734_2524_1_516 P ec91734_2524_1_59 ec91734_2524_1_141 (nat_lit 3519) (ec91734_2524_1_514 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2524_1_629 P))) (ec91734_2524_1_517 P ec91734_2524_1_332 ec91734_2524_1_184 (nat_lit 256) (ec91734_2524_1_510 P ec91734_2524_1_18 ec91734_2524_1_332 ec91734_2524_1_183 (ec91734_2524_1_603 P))) ec91734_2524_1_707

theorem ec91734_2524_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_509 P) ec91734_2524_1_346 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_509 P) (Nat.add ec91734_2524_1_314 ec91734_2524_1_346) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_509 P) ec91734_2524_1_314 ec91734_2524_1_346 Bool.true Bool.false (ec91734_2524_1_710 P)

theorem ec91734_2524_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_551 ec91734_2524_1_604) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_654 P u ec91734_2524_1_551 ec91734_2524_1_604 Bool.false Bool.false (ec91734_2524_1_708 P u)

theorem ec91734_2524_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_509 P) (Nat.add ec91734_2524_1_314 ec91734_2524_1_346) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_711 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2524_1_509 P) ec91734_2524_1_323 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2524_1_509 P) ec91734_2524_1_332 (ec91734_2524_1_86 P) ec91734_2524_1_200 ec91734_2524_1_225 (ec91734_2524_1_514 P ec91734_2524_1_18 ec91734_2524_1_332 ec91734_2524_1_183 (ec91734_2524_1_603 P)) (ec91734_2524_1_510 P ec91734_2524_1_36 (ec91734_2524_1_86 P) ec91734_2524_1_416 (ec91734_2524_1_513 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec91734_2524_1_311 (ec91734_2524_1_52 P) (ec91734_2524_1_337 P) ec91734_2524_1_663)))

theorem ec91734_2524_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2524_1_496 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec91734_2524_1_423 P u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_397 ec91734_2524_1_365) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_650 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec91734_2524_1_423 P u)) (ec91734_2524_1_496 P u) ec91734_2524_1_397 ec91734_2524_1_365 (ec91734_2524_1_656 P u (ec91734_2524_1_423 P u) ec91734_2524_1_387 (nat_lit 100) (ec91734_2524_1_672 P u)) (ec91734_2524_1_646 P u ec91734_2524_1_40 (ec91734_2524_1_496 P u) (ec91734_2524_1_559 P u) (ec91734_2524_1_675 P u))

theorem ec91734_2524_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_397 ec91734_2524_1_365) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_714 P u (ec91734_2524_1_456 P u).2.1

theorem ec91734_2524_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2524_1_496 P u) (ec91734_2524_1_32 P))) (Nat.add ec91734_2524_1_361 ec91734_2524_1_379) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_651 P u (ec91734_2524_1_496 P u) (ec91734_2524_1_32 P) ec91734_2524_1_361 ec91734_2524_1_379 (ec91734_2524_1_647 P u ec91734_2524_1_40 (ec91734_2524_1_496 P u) (ec91734_2524_1_559 P u) (ec91734_2524_1_675 P u)) (ec91734_2524_1_647 P u ec91734_2524_1_136 (ec91734_2524_1_32 P) (ec91734_2524_1_600 P u) (ec91734_2524_1_673 P u))

theorem ec91734_2524_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2524_1_523) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_652 P u ec91734_2524_1_523 Bool.false (nat_lit 99) (ec91734_2524_1_715 P u)

theorem ec91734_2524_1_718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_648 P u) (ec91734_2524_1_521 P u) ec91734_2524_1_356 → @Eq.{1} Real (ec91734_2524_1_521 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2524_1_496 P u) (ec91734_2524_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_515 ec91734_2524_1_356) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_650 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2524_1_496 P u) (ec91734_2524_1_32 P)) (ec91734_2524_1_521 P u) ec91734_2524_1_515 ec91734_2524_1_356 (ec91734_2524_1_716 P u)

theorem ec91734_2524_1_719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2524_1_111 (ec91734_2524_1_149 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_134 (ec91734_2524_1_472 P) (Nat.add ec91734_2524_1_314 ec91734_2524_1_346) ec91734_2524_1_111 (ec91734_2524_1_149 P) ec91734_2524_1_186 (Nat.mul (nat_lit 256) ec91734_2524_1_244) (ec91734_2524_1_517 P ec91734_2524_1_59 ec91734_2524_1_142 (nat_lit 3519) (ec91734_2524_1_510 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2524_1_629 P))) (ec91734_2524_1_516 P (ec91734_2524_1_86 P) ec91734_2524_1_244 (nat_lit 256) (ec91734_2524_1_514 P ec91734_2524_1_36 (ec91734_2524_1_86 P) ec91734_2524_1_416 (ec91734_2524_1_513 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2524_1_713 P)

theorem ec91734_2524_1_720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_421 P) (Nat.add ec91734_2524_1_190 ec91734_2524_1_257) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_421 P) ec91734_2524_1_111 (ec91734_2524_1_149 P) ec91734_2524_1_190 ec91734_2524_1_257 (ec91734_2524_1_434 P ec91734_2524_1_59 ec91734_2524_1_141 (nat_lit 3519) (ec91734_2524_1_427 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2524_1_599 P))) (ec91734_2524_1_431 P (ec91734_2524_1_86 P) ec91734_2524_1_225 (nat_lit 256) (ec91734_2524_1_424 P ec91734_2524_1_36 (ec91734_2524_1_86 P) (ec91734_2524_1_293 P) (ec91734_2524_1_422 P))) (ec91734_2524_1_719 P)

theorem ec91734_2524_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_566 ec91734_2524_1_567) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_654 P u ec91734_2524_1_566 ec91734_2524_1_567 Bool.false Bool.false (ec91734_2524_1_652 P u ec91734_2524_1_564 Bool.false (nat_lit 989999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2524_1_648 P u) (ec91734_2524_1_325 P) (ec91734_2524_1_298 P) ec91734_2524_1_418 ec91734_2524_1_441 (ec91734_2524_1_647 P u ec91734_2524_1_270 (ec91734_2524_1_325 P) (ec91734_2524_1_635 P u) (ec91734_2524_1_668 P u)) (ec91734_2524_1_646 P u ec91734_2524_1_294 (ec91734_2524_1_298 P) (ec91734_2524_1_640 P u) (ec91734_2524_1_664 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2524_1_298 P)).2)) (ec91734_2524_1_652 P u ec91734_2524_1_565 Bool.false (nat_lit 99) (ec91734_2524_1_650 P u (ec91734_2524_1_255 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec91734_2524_1_413 P u)) ec91734_2524_1_451 ec91734_2524_1_406 (ec91734_2524_1_647 P u ec91734_2524_1_303 (ec91734_2524_1_255 P u) (ec91734_2524_1_642 P u) (ec91734_2524_1_645 P u)) (ec91734_2524_1_657 P u (ec91734_2524_1_413 P u) ec91734_2524_1_396 (nat_lit 10000) (ec91734_2524_1_646 P u ec91734_2524_1_241 (ec91734_2524_1_413 P u) (ec91734_2524_1_623 P u) (ec91734_2524_1_670 P u))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2524_1_413 P u) (ec91734_2524_1_240 P u) Bool.false (nat_lit 1) (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec91734_2524_1_240 P u) ec91734_2524_1_295 Bool.false (nat_lit 1) (nat_lit 10000) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec91734_2524_1_282 Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))))))

theorem ec91734_2524_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_601 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_530 ec91734_2524_1_601) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_654 P u ec91734_2524_1_530 ec91734_2524_1_601 Bool.false Bool.false (ec91734_2524_1_717 P u)

theorem ec91734_2524_1_723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_421 P) ec91734_2524_1_339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_421 P) (Nat.add ec91734_2524_1_327 ec91734_2524_1_339) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_421 P) ec91734_2524_1_327 ec91734_2524_1_339 Bool.true Bool.false (ec91734_2524_1_720 P)

theorem ec91734_2524_1_724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT ec91734_2524_1_301 ec91734_2524_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_381 ec91734_2524_1_349) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_655 P u ec91734_2524_1_301 ec91734_2524_1_115 ec91734_2524_1_381 ec91734_2524_1_349 (ec91734_2524_1_656 P u ec91734_2524_1_289 ec91734_2524_1_373 (nat_lit 100) (ec91734_2524_1_647 P u ec91734_2524_1_70 ec91734_2524_1_289 (ec91734_2524_1_592 P u) (ec91734_2524_1_674 P u))) (ec91734_2524_1_681 P u)

theorem ec91734_2524_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_381 ec91734_2524_1_349) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_724 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec91734_2524_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_421 P) (Nat.add ec91734_2524_1_327 ec91734_2524_1_339) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_723 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2524_1_421 P) ec91734_2524_1_318 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2524_1_421 P) (ec91734_2524_1_86 P) (ec91734_2524_1_34 P) ec91734_2524_1_244 ec91734_2524_1_184 (ec91734_2524_1_427 P ec91734_2524_1_36 (ec91734_2524_1_86 P) (ec91734_2524_1_293 P) (ec91734_2524_1_422 P)) (ec91734_2524_1_424 P ec91734_2524_1_18 (ec91734_2524_1_34 P) ec91734_2524_1_183 (ec91734_2524_1_584 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2524_1_52 P) (ec91734_2524_1_0 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2524_1_311 (ec91734_2524_1_52 P) ec91734_2524_1_663 (ec91734_2524_1_337 P)))))

theorem ec91734_2524_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2524_1_111 (ec91734_2524_1_83 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_134 (ec91734_2524_1_382 P) ec91734_2524_1_467 ec91734_2524_1_111 (ec91734_2524_1_83 P) ec91734_2524_1_186 ec91734_2524_1_246 (ec91734_2524_1_431 P ec91734_2524_1_59 ec91734_2524_1_142 (nat_lit 3519) (ec91734_2524_1_424 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2524_1_599 P))) (ec91734_2524_1_434 P (ec91734_2524_1_34 P) ec91734_2524_1_200 (nat_lit 256) (ec91734_2524_1_427 P ec91734_2524_1_18 (ec91734_2524_1_34 P) ec91734_2524_1_183 (ec91734_2524_1_584 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2524_1_726 P)

theorem ec91734_2524_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_490 P) (Nat.add ec91734_2524_1_235 ec91734_2524_1_261) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_490 P) ec91734_2524_1_111 (ec91734_2524_1_83 P) ec91734_2524_1_235 ec91734_2524_1_261 (ec91734_2524_1_494 P ec91734_2524_1_59 ec91734_2524_1_163 (nat_lit 3519) (ec91734_2524_1_488 P ec91734_2524_1_15 ec91734_2524_1_59 (ec91734_2524_1_331 P) (ec91734_2524_1_595 P))) (ec91734_2524_1_495 P (ec91734_2524_1_34 P) ec91734_2524_1_243 (nat_lit 256) (ec91734_2524_1_489 P ec91734_2524_1_41 (ec91734_2524_1_34 P) (ec91734_2524_1_389 P) (ec91734_2524_1_492 P))) (ec91734_2524_1_727 P)

theorem ec91734_2524_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_490 P) (Nat.mul (Nat.succ (nat_lit 229)) ec91734_2524_1_355) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_493 P ec91734_2524_1_355 Bool.true (nat_lit 229) (ec91734_2524_1_728 P)

theorem ec91734_2524_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_490 P) ec91734_2524_1_340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_490 P) (Nat.add ec91734_2524_1_368 ec91734_2524_1_340) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_490 P) ec91734_2524_1_368 ec91734_2524_1_340 Bool.true Bool.false (ec91734_2524_1_729 P)

theorem ec91734_2524_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_490 P) (Nat.add ec91734_2524_1_368 ec91734_2524_1_340) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_730 P (ec91734_2524_1_493 P ec91734_2524_1_313 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2524_1_490 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 230) (ec91734_2524_1_34 P)) (ec91734_2524_1_297 P) ec91734_2524_1_264 ec91734_2524_1_127 (ec91734_2524_1_494 P (ec91734_2524_1_34 P) ec91734_2524_1_237 (nat_lit 230) (ec91734_2524_1_488 P ec91734_2524_1_41 (ec91734_2524_1_34 P) (ec91734_2524_1_389 P) (ec91734_2524_1_492 P))) (ec91734_2524_1_489 P (nat_lit 1) (ec91734_2524_1_297 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec91734_2524_1_625 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91734_2524_1_0 P) ec91734_2524_1_42 (@Eq.refl.{1} Bool Bool.true)).2.2.1))

theorem ec91734_2524_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2524_1_117 (ec91734_2524_1_306 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3474024) ec91734_2524_1_76 (ec91734_2524_1_453 P) (Nat.add ec91734_2524_1_368 ec91734_2524_1_340) ec91734_2524_1_117 (ec91734_2524_1_306 P) (Nat.mul (nat_lit 404685) ec91734_2524_1_165) (Nat.mul (nat_lit 128) ec91734_2524_1_140) (ec91734_2524_1_495 P ec91734_2524_1_59 ec91734_2524_1_165 (nat_lit 404685) (ec91734_2524_1_489 P ec91734_2524_1_15 ec91734_2524_1_59 (ec91734_2524_1_331 P) (ec91734_2524_1_595 P))) (ec91734_2524_1_494 P (ec91734_2524_1_297 P) ec91734_2524_1_140 (nat_lit 128) (ec91734_2524_1_488 P (nat_lit 1) (ec91734_2524_1_297 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec91734_2524_1_625 P))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec91734_2524_1_731 P)

theorem ec91734_2524_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_527 P) (Nat.add ec91734_2524_1_172 ec91734_2524_1_214) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_532 P ec91734_2524_1_117 (ec91734_2524_1_306 P) ec91734_2524_1_172 ec91734_2524_1_214 (ec91734_2524_1_536 P ec91734_2524_1_59 ec91734_2524_1_146 (nat_lit 404685) (ec91734_2524_1_531 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106119299584)) (ec91734_2524_1_632 P))) (ec91734_2524_1_539 P (ec91734_2524_1_297 P) ec91734_2524_1_198 (nat_lit 128) (ec91734_2524_1_529 P ec91734_2524_1_9 (ec91734_2524_1_297 P) ec91734_2524_1_173 (ec91734_2524_1_608 P))) (ec91734_2524_1_732 P)

theorem ec91734_2524_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_547 P) (Nat.add ec91734_2524_1_180 ec91734_2524_1_230) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_547 P) ec91734_2524_1_117 (ec91734_2524_1_306 P) ec91734_2524_1_180 ec91734_2524_1_230 (ec91734_2524_1_550 P ec91734_2524_1_59 ec91734_2524_1_143 (nat_lit 404685) (ec91734_2524_1_545 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1619764)) (ec91734_2524_1_636 P))) (ec91734_2524_1_553 P (ec91734_2524_1_297 P) ec91734_2524_1_201 (nat_lit 128) (ec91734_2524_1_549 P ec91734_2524_1_7 (ec91734_2524_1_297 P) ec91734_2524_1_164 (ec91734_2524_1_611 P))) (ec91734_2524_1_732 P)

theorem ec91734_2524_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2524_1_521 P u) (ec91734_2524_1_33 u ec91734_2524_1_299) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_354 ec91734_2524_1_544) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_680 P u (ec91734_2524_1_709 P u)

theorem ec91734_2524_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_527 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2524_1_322) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_535 P ec91734_2524_1_322 Bool.true (nat_lit 65535) (ec91734_2524_1_733 P)

theorem ec91734_2524_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_547 P) ec91734_2524_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_547 P) (Nat.add ec91734_2524_1_319 ec91734_2524_1_343) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_547 P) ec91734_2524_1_319 ec91734_2524_1_343 Bool.true Bool.false (ec91734_2524_1_734 P)

theorem ec91734_2524_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_527 P) ec91734_2524_1_411 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_527 P) (Nat.add ec91734_2524_1_342 ec91734_2524_1_411) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_527 P) ec91734_2524_1_342 ec91734_2524_1_411 Bool.true Bool.true (ec91734_2524_1_736 P)

theorem ec91734_2524_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_547 P) (Nat.add ec91734_2524_1_319 ec91734_2524_1_343) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_737 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2524_1_547 P) ec91734_2524_1_309 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2524_1_547 P) (ec91734_2524_1_297 P) (ec91734_2524_1_310 P) ec91734_2524_1_182 ec91734_2524_1_245 (ec91734_2524_1_545 P ec91734_2524_1_7 (ec91734_2524_1_297 P) ec91734_2524_1_164 (ec91734_2524_1_611 P)) (ec91734_2524_1_549 P ec91734_2524_1_39 (ec91734_2524_1_310 P) (ec91734_2524_1_388 P) (ec91734_2524_1_546 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec91734_2524_1_285 P))))

theorem ec91734_2524_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_527 P) (Nat.add ec91734_2524_1_342 ec91734_2524_1_411) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_738 P (ec91734_2524_1_535 P ec91734_2524_1_391 Bool.true (nat_lit 127) (ec91734_2524_1_532 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2524_1_297 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2524_1_285 P) ec91734_2524_1_94) ec91734_2524_1_213 ec91734_2524_1_321 (ec91734_2524_1_536 P (ec91734_2524_1_297 P) ec91734_2524_1_192 (nat_lit 65536) (ec91734_2524_1_531 P ec91734_2524_1_9 (ec91734_2524_1_297 P) ec91734_2524_1_173 (ec91734_2524_1_608 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2524_1_527 P) (ec91734_2524_1_285 P) ec91734_2524_1_94 ec91734_2524_1_233 ec91734_2524_1_199 (ec91734_2524_1_529 P ec91734_2524_1_54 (ec91734_2524_1_285 P) (ec91734_2524_1_390 P) (ec91734_2524_1_526 P)) (ec91734_2524_1_563 P (nat_lit 1048576) (ec91734_2524_1_639 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2524_1_285 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91734_2524_1_0 P) ec91734_2524_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 115))).1)))

theorem ec91734_2524_1_741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2524_1_117 (ec91734_2524_1_330 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1619764) ec91734_2524_1_73 (ec91734_2524_1_522 P) (Nat.add ec91734_2524_1_319 ec91734_2524_1_343) ec91734_2524_1_117 (ec91734_2524_1_330 P) (Nat.mul (nat_lit 404685) ec91734_2524_1_122) (Nat.mul (nat_lit 128) ec91734_2524_1_218) (ec91734_2524_1_553 P ec91734_2524_1_59 ec91734_2524_1_122 (nat_lit 404685) (ec91734_2524_1_549 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1619764)) (ec91734_2524_1_636 P))) (ec91734_2524_1_550 P (ec91734_2524_1_310 P) ec91734_2524_1_218 (nat_lit 128) (ec91734_2524_1_545 P ec91734_2524_1_39 (ec91734_2524_1_310 P) (ec91734_2524_1_388 P) (ec91734_2524_1_546 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2524_1_739 P)

theorem ec91734_2524_1_742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2524_1_521 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2524_1_496 P u) (ec91734_2524_1_32 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_515 ec91734_2524_1_356) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_718 P u (ec91734_2524_1_646 P u ec91734_2524_1_4 (ec91734_2524_1_521 P u) ec91734_2524_1_187 (ec91734_2524_1_676 P u))

theorem ec91734_2524_1_743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2524_1_98 (ec91734_2524_1_285 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 106119299584) ec91734_2524_1_78 (ec91734_2524_1_506 P) (Nat.add ec91734_2524_1_342 ec91734_2524_1_411) ec91734_2524_1_98 (ec91734_2524_1_285 P) (Nat.mul (nat_lit 206150144) ec91734_2524_1_155) (ec91734_2524_1_104 ec91734_2524_1_54) (ec91734_2524_1_563 P (nat_lit 206150144) (ec91734_2524_1_639 P)) (ec91734_2524_1_531 P ec91734_2524_1_54 (ec91734_2524_1_285 P) (ec91734_2524_1_390 P) (ec91734_2524_1_526 P)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec91734_2524_1_740 P)

theorem ec91734_2524_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_515 ec91734_2524_1_356) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_742 P u ((ec91734_2524_1_502 P u).2.2.2.2.2.2.2.2.2.2.1 (ec91734_2524_1_610 P u))

theorem ec91734_2524_1_745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) (Nat.add ec91734_2524_1_232 ec91734_2524_1_284) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_575 P ec91734_2524_1_117 (ec91734_2524_1_330 P) ec91734_2524_1_232 ec91734_2524_1_284 (ec91734_2524_1_578 P ec91734_2524_1_59 ec91734_2524_1_204 (nat_lit 404685) (ec91734_2524_1_568 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16525320)) (ec91734_2524_1_658 P))) (ec91734_2524_1_574 P (ec91734_2524_1_310 P) ec91734_2524_1_267 (nat_lit 128) (ec91734_2524_1_573 P ec91734_2524_1_89 (ec91734_2524_1_310 P) ec91734_2524_1_455 (ec91734_2524_1_572 P))) (ec91734_2524_1_741 P)

theorem ec91734_2524_1_746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2524_1_571) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_652 P u ec91734_2524_1_571 Bool.false (nat_lit 99) (ec91734_2524_1_744 P u)

theorem ec91734_2524_1_747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_537 P) (Nat.add ec91734_2524_1_197 ec91734_2524_1_238) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2524_1_537 P) ec91734_2524_1_98 (ec91734_2524_1_285 P) ec91734_2524_1_197 ec91734_2524_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_537 P) ec91734_2524_1_59 ec91734_2524_1_147 (nat_lit 206150144) (ec91734_2524_1_533 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec91734_2524_1_633 P))) (ec91734_2524_1_534 P ec91734_2524_1_49 (ec91734_2524_1_285 P) (ec91734_2524_1_393 P) (ec91734_2524_1_540 P)) (ec91734_2524_1_743 P)

theorem ec91734_2524_1_748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) (Nat.mul (Nat.succ (nat_lit 9)) ec91734_2524_1_374) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_579 P ec91734_2524_1_374 Bool.true (nat_lit 9) (ec91734_2524_1_745 P)

theorem ec91734_2524_1_749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_537 P) ec91734_2524_1_315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_537 P) (Nat.add ec91734_2524_1_316 ec91734_2524_1_315) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_537 P) ec91734_2524_1_316 ec91734_2524_1_315 Bool.true Bool.false (ec91734_2524_1_747 P)

theorem ec91734_2524_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) ec91734_2524_1_266 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) (Nat.add ec91734_2524_1_383 ec91734_2524_1_266) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_576 P ec91734_2524_1_383 ec91734_2524_1_266 Bool.true Bool.true (ec91734_2524_1_748 P)

theorem ec91734_2524_1_751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_537 P) (Nat.add ec91734_2524_1_316 ec91734_2524_1_315) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_749 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2524_1_537 P) (ec91734_2524_1_298 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2524_1_285 P)) ec91734_2524_1_171 ec91734_2524_1_231 (ec91734_2524_1_533 P ec91734_2524_1_11 (ec91734_2524_1_298 P) ec91734_2524_1_194 (ec91734_2524_1_609 P)) (ec91734_2524_1_533 P ec91734_2524_1_49 (ec91734_2524_1_285 P) (ec91734_2524_1_393 P) (ec91734_2524_1_540 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec91734_2524_1_285 P)))

theorem ec91734_2524_1_752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) (Nat.add ec91734_2524_1_383 ec91734_2524_1_266) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_750 P (ec91734_2524_1_579 P ec91734_2524_1_227 Bool.true (nat_lit 3989505) (ec91734_2524_1_575 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2524_1_59 (nat_lit 0) ec91734_2524_1_188 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2524_1_570 P)) (ec91734_2524_1_660 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec91734_2524_1_753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91734_2524_1_298 P) ec91734_2524_1_135 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 824600584) ec91734_2524_1_84 (ec91734_2524_1_508 P) (Nat.add ec91734_2524_1_316 ec91734_2524_1_315) (ec91734_2524_1_298 P) ec91734_2524_1_135 (ec91734_2524_1_101 ec91734_2524_1_11) ec91734_2524_1_202 (ec91734_2524_1_534 P ec91734_2524_1_11 (ec91734_2524_1_298 P) ec91734_2524_1_194 (ec91734_2524_1_609 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2524_1_537 P) ec91734_2524_1_98 ec91734_2524_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2524_1_537 P) ec91734_2524_1_59 ec91734_2524_1_138 (nat_lit 206150144) (ec91734_2524_1_534 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec91734_2524_1_633 P)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2524_1_751 P)

theorem ec91734_2524_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_439 P) (Nat.add ec91734_2524_1_156 ec91734_2524_1_137) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_443 P (ec91734_2524_1_298 P) ec91734_2524_1_135 ec91734_2524_1_156 ec91734_2524_1_137 (ec91734_2524_1_437 P ec91734_2524_1_24 (ec91734_2524_1_298 P) ec91734_2524_1_203 (ec91734_2524_1_438 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2524_1_439 P) ec91734_2524_1_59 ec91734_2524_1_72 (nat_lit 206150144) (ec91734_2524_1_437 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600580)) (ec91734_2524_1_586 P))) (ec91734_2524_1_753 P)

theorem ec91734_2524_1_755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_439 P) ec91734_2524_1_208 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_439 P) (Nat.add ec91734_2524_1_278 ec91734_2524_1_208) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2524_1_439 P) ec91734_2524_1_278 ec91734_2524_1_208 Bool.true Bool.true (ec91734_2524_1_754 P)

theorem ec91734_2524_1_756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_439 P) (Nat.add ec91734_2524_1_278 ec91734_2524_1_208) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_755 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2524_1_439 P) ec91734_2524_1_121 Bool.true (nat_lit 206150143) (ec91734_2524_1_443 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2524_1_59 (nat_lit 0) ec91734_2524_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2524_1_439 P)) (ec91734_2524_1_440 P (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600580)) (ec91734_2524_1_586 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec91734_2524_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2524_1_305 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 824600580) ec91734_2524_1_37 (ec91734_2524_1_394 P) (Nat.add ec91734_2524_1_278 ec91734_2524_1_208) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2524_1_305 P) (nat_lit 0) ec91734_2524_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2524_1_439 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2524_1_439 P) (ec91734_2524_1_298 P) ec91734_2524_1_139 (ec91734_2524_1_440 P ec91734_2524_1_24 (ec91734_2524_1_298 P) ec91734_2524_1_203 (ec91734_2524_1_438 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2524_1_756 P)

theorem ec91734_2524_1_758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec91734_2524_1_298 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec91734_2524_1_59)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2524_1_298 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec91734_2524_1_59) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0) (nat_lit 64) (ec91734_2524_1_298 P) ec91734_2524_1_59 (ec91734_2524_1_757 P)

theorem ec91734_2524_1_759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2524_1_369 (ec91734_2524_1_310 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2524_1_305 P) ec91734_2524_1_116 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2524_1_305 P) ec91734_2524_1_116) (ec91734_2524_1_310 P) ec91734_2524_1_369 (ec91734_2524_1_758 P)

theorem ec91734_2524_1_760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_371 ec91734_2524_1_507) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_697 P u (ec91734_2524_1_725 P u)

theorem ec91734_2524_1_761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_551 ec91734_2524_1_604) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_712 P u (ec91734_2524_1_721 P u)

theorem ec91734_2524_1_762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_570 P) (Nat.add ec91734_2524_1_457 ec91734_2524_1_458) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_576 P ec91734_2524_1_457 ec91734_2524_1_458 Bool.true Bool.true (ec91734_2524_1_576 P ec91734_2524_1_276 ec91734_2524_1_377 Bool.false Bool.true (ec91734_2524_1_579 P ec91734_2524_1_260 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2524_1_570 P) ec91734_2524_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2524_1_220 (nat_lit 0) (ec91734_2524_1_568 P ec91734_2524_1_10 ec91734_2524_1_99 ec91734_2524_1_193 (ec91734_2524_1_641 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2524_1_570 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec91734_2524_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec91734_2524_1_579 P ec91734_2524_1_363 Bool.true (nat_lit 8191) (ec91734_2524_1_575 P ec91734_2524_1_302 ec91734_2524_1_93 ec91734_2524_1_275 ec91734_2524_1_247 (ec91734_2524_1_578 P ec91734_2524_1_289 ec91734_2524_1_253 (nat_lit 10) (ec91734_2524_1_568 P ec91734_2524_1_47 ec91734_2524_1_289 ec91734_2524_1_307 (ec91734_2524_1_627 P))) (ec91734_2524_1_574 P ec91734_2524_1_59 ec91734_2524_1_188 (nat_lit 7) (ec91734_2524_1_660 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec91734_2524_1_46 ec91734_2524_1_384 (Nat.add ec91734_2524_1_189 ec91734_2524_1_131) ec91734_2524_1_302 ec91734_2524_1_93 (Nat.mul (nat_lit 10) ec91734_2524_1_152) (Nat.mul (nat_lit 7) ec91734_2524_1_75) (ec91734_2524_1_436 ec91734_2524_1_289 ec91734_2524_1_152 (nat_lit 10) (ec91734_2524_1_420 ec91734_2524_1_26 ec91734_2524_1_289 ec91734_2524_1_167 ec91734_2524_1_430)) (ec91734_2524_1_435 ec91734_2524_1_59 ec91734_2524_1_75 (nat_lit 7) (ec91734_2524_1_429 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec91734_2524_1_585)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91734_2524_1_426 ec91734_2524_1_301 ec91734_2524_1_115 ec91734_2524_1_189 ec91734_2524_1_131 (ec91734_2524_1_435 ec91734_2524_1_289 ec91734_2524_1_119 (nat_lit 100) (ec91734_2524_1_429 ec91734_2524_1_26 ec91734_2524_1_289 ec91734_2524_1_167 ec91734_2524_1_430)) (ec91734_2524_1_436 ec91734_2524_1_59 ec91734_2524_1_82 (nat_lit 70) (ec91734_2524_1_420 (nat_lit 1) ec91734_2524_1_59 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec91734_2524_1_585)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec91734_2524_1_752 P)

theorem ec91734_2524_1_763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2524_1_369 (ec91734_2524_1_310 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16525320) ec91734_2524_1_123 (ec91734_2524_1_560 P) (Nat.add ec91734_2524_1_457 ec91734_2524_1_458) ec91734_2524_1_369 (ec91734_2524_1_310 P) (Nat.add ec91734_2524_1_226 ec91734_2524_1_268) (ec91734_2524_1_160 ec91734_2524_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2524_1_570 P) ec91734_2524_1_99 ec91734_2524_1_304 ec91734_2524_1_226 ec91734_2524_1_268 (ec91734_2524_1_573 P ec91734_2524_1_10 ec91734_2524_1_99 ec91734_2524_1_193 (ec91734_2524_1_641 P)) (ec91734_2524_1_574 P ec91734_2524_1_289 ec91734_2524_1_263 (nat_lit 64) (ec91734_2524_1_573 P ec91734_2524_1_47 ec91734_2524_1_289 ec91734_2524_1_307 (ec91734_2524_1_627 P)))) (ec91734_2524_1_568 P ec91734_2524_1_89 (ec91734_2524_1_310 P) ec91734_2524_1_455 (ec91734_2524_1_572 P)) (nat_lit 1279) (@Eq.refl.{1} Bool Bool.true) (ec91734_2524_1_762 P)

theorem ec91734_2524_1_764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_557 ec91734_2524_1_580) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_703 P u (ec91734_2524_1_746 P u)

theorem ec91734_2524_1_767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_530 ec91734_2524_1_601) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_722 P u (ec91734_2524_1_764 P u)

theorem ec91734_2524_1_768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_634 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_624 ec91734_2524_1_634) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_654 P u ec91734_2524_1_624 ec91734_2524_1_634 Bool.false Bool.true (ec91734_2524_1_767 P u)

theorem ec91734_2524_1_769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2524_1_305 P) ec91734_2524_1_116 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2524_1_759 P (ec91734_2524_1_763 P)

theorem ec91734_2524_1_770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2524_1_116 (ec91734_2524_1_305 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91734_2524_1_305 P) ec91734_2524_1_116 (ec91734_2524_1_769 P)

theorem ec91734_2524_1_772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_348 ec91734_2524_1_442) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_706 P u (ec91734_2524_1_770 P)

theorem ec91734_2524_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.mul (Nat.succ (nat_lit 989999)) ec91734_2524_1_542) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_652 P u ec91734_2524_1_542 Bool.true (nat_lit 989999) (ec91734_2524_1_772 P u)

theorem ec91734_2524_1_775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_583 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_552 ec91734_2524_1_583) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_654 P u ec91734_2524_1_552 ec91734_2524_1_583 Bool.true Bool.false (ec91734_2524_1_773 P u)

theorem ec91734_2524_1_779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_162 (ec91734_2524_1_612 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_619 P u

theorem ec91734_2524_1_780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_145 (ec91734_2524_1_606 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_661 P u

theorem ec91734_2524_1_781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_617 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2524_1_617 P u) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_617 P u) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_620 P u

theorem ec91734_2524_1_784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2524_1_162 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_616 P u

theorem ec91734_2524_1_785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_38 (ec91734_2524_1_590 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_665 P u

theorem ec91734_2524_1_786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2524_1_162 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_618 P u

theorem ec91734_2524_1_788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_17 (ec91734_2524_1_541 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_666 P u

theorem ec91734_2524_1_789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2524_1_518 P u))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2524_1_518 P u))) (ec91734_2524_1_518 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_519 P u

theorem ec91734_2524_1_792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec91734_2524_1_162 (ec91734_2524_1_612 P u) ec91734_2524_1_79 (ec91734_2524_1_602 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_662 P u

theorem ec91734_2524_1_793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_617 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_617 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_617 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2524_1_621 P u

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


