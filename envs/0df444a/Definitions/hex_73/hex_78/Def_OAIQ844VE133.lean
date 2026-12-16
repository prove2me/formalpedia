-- Prove2me | Definitions.hex_73.hex_78.Def_OAIQ844VE133
-- name    : OAIQ844VE133
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:35:20.667664+00:00
-- url     : https://prove2.me/theorems/737859cd-d3ce-533e-a9c2-9d0799788114
-- title:
--   Definitions bundle OAIQ844VE133 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 445 declarations of OpenAI's Lean: 107 definitions and 338 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1017`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1044`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1243`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1250`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1265`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1266`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1321`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1335`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1525`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1540`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1589`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1652`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_225`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_293`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_418`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_457`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_538`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_547`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_556`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_576`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_586`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_589`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_632`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_639`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_656`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_665`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_673`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_689`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_698`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_708`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_711`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_718`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_741`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_742`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_944`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_979`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_5092_1_280`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_5092_1_296` and 67 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_SimulationPrimes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE112`, `OAIQ844VE114`, `OAIQ844VE116`, `OAIQ844VE117` and `OAIQ844VE119` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE148`, `OAIQ844VE151`, `OAIQ844VE152`, `OAIQ844VE153`, `OAIQ844VE155` and `OAIQ844VE161`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_32.hex_5f.Def_OAIQ844VE112
import Definitions.hex_bb.hex_51.Def_OAIQ844VE114
import Definitions.hex_32.hex_6f.Def_OAIQ844VE116
import Definitions.hex_67.hex_bd.Def_OAIQ844VE117
import Definitions.hex_17.hex_27.Def_OAIQ844VE119

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

omit g in
@[reducible] noncomputable def ec48127_5092_1_280 :
    Nat :=
  ec48127_5092_1_156 ec48127_5092_1_22

omit g in
@[reducible] noncomputable def ec48127_5092_1_296 :
    Nat :=
  ec48127_5092_1_141 ec48127_5092_1_47

omit g in
@[reducible] noncomputable def ec48127_5092_1_301 :
    Nat :=
  ec48127_5092_1_147 ec48127_5092_1_60

omit g in
@[reducible] noncomputable def ec48127_5092_1_303 :
    Nat :=
  ec48127_5092_1_152 ec48127_5092_1_60

omit g in
@[reducible] noncomputable def ec48127_5092_1_307 :
    Nat :=
  ec48127_5092_1_156 ec48127_5092_1_62

omit g in
@[reducible] noncomputable def ec48127_5092_1_319 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_5092_1_229

omit g in
@[reducible] noncomputable def ec48127_5092_1_323 :
    Nat :=
  ec48127_5092_1_137 ec48127_5092_1_47

omit g in
@[reducible] noncomputable def ec48127_5092_1_325 :
    Nat :=
  ec48127_5092_1_159 ec48127_5092_1_62

omit g in
@[reducible] noncomputable def ec48127_5092_1_336 :
    Nat :=
  Nat.mul (nat_lit 12800) ec48127_5092_1_325

omit g in
@[reducible] noncomputable def ec48127_5092_1_338 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_5092_1_307

omit g in
@[reducible] noncomputable def ec48127_5092_1_343 :
    Nat :=
  Nat.mul (nat_lit 256) ec48127_5092_1_303

omit g in
@[reducible] noncomputable def ec48127_5092_1_413 :
    Nat :=
  Nat.add ec48127_5092_1_228 ec48127_5092_1_319

omit g in
theorem ec48127_5092_1_660 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_585 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_5092_1_84) ec48127_5092_1_276 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_5092_1_585 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_5092_1_84)) (Nat.mul n ec48127_5092_1_276) :=
  ec48127_5092_1_593 ec48127_5092_1_84 ec48127_5092_1_276

omit g in
theorem ec48127_5092_1_813 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec48127_5092_1_183 ec48127_5092_1_535) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_5092_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_5092_1_183 (nat_lit 1)) :=
  ec48127_5092_1_581 (nat_lit 1) ec48127_5092_1_84 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec48127_5092_1_804

omit g in
theorem ec48127_5092_1_998 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_5092_1_826 B K H a) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) ↦ ec48127_5092_1_832 B K H a

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec48127_8529_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_75

omit g in
@[reducible] noncomputable def ec48127_8529_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_72

omit g in
@[reducible] noncomputable def ec48127_8529_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_72

omit g in
@[reducible] noncomputable def ec48127_8529_1_114 :
    Nat :=
  ec48127_8529_1_82 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_119 :
    Nat :=
  ec48127_8529_1_94 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_121 :
    Nat :=
  ec48127_8529_1_89 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_115

omit g in
@[reducible] noncomputable def ec48127_8529_1_157 :
    Nat :=
  ec48127_8529_1_89 ec48127_8529_1_39

omit g in
@[reducible] noncomputable def ec48127_8529_1_158 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_8529_1_114

omit g in
@[reducible] noncomputable def ec48127_8529_1_169 :
    Nat :=
  ec48127_8529_1_94 ec48127_8529_1_39

omit g in
@[reducible] noncomputable def ec48127_8529_1_179 :
    Nat :=
  ec48127_8529_1_80 ec48127_8529_1_21

omit g in
@[reducible] noncomputable def ec48127_8529_1_184 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_103

omit g in
@[reducible] noncomputable def ec48127_8529_1_188 :
    Nat :=
  Nat.mul (nat_lit 70) ec48127_8529_1_121

omit g in
@[reducible] noncomputable def ec48127_8529_1_206 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_191

omit g in
@[reducible] noncomputable def ec48127_8529_1_212 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_164

omit g in
@[reducible] noncomputable def ec48127_8529_1_213 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_164

omit g in
@[reducible] noncomputable def ec48127_8529_1_216 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_191

omit g in
@[reducible] noncomputable def ec48127_8529_1_232 :
    Nat :=
  ec48127_8529_1_206 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_246 :
    Nat :=
  ec48127_8529_1_212 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_248 :
    Nat :=
  ec48127_8529_1_213 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_255 :
    Nat :=
  Nat.mul (nat_lit 100) ec48127_8529_1_169

omit g in
@[reducible] noncomputable def ec48127_8529_1_276 :
    Nat :=
  ec48127_8529_1_216 (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_287 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec48127_8529_1_184

omit g in
@[reducible] noncomputable def ec48127_8529_1_289 :
    Nat :=
  Nat.mul (nat_lit 7) ec48127_8529_1_276

omit g in
@[reducible] noncomputable def ec48127_8529_1_291 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_8529_1_248

omit g in
@[reducible] noncomputable def ec48127_8529_1_297 :
    Nat :=
  ec48127_8529_1_216 ec48127_8529_1_8

omit g in
@[reducible] noncomputable def ec48127_8529_1_299 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_276

omit g in
@[reducible] noncomputable def ec48127_8529_1_307 :
    Nat :=
  ec48127_8529_1_206 ec48127_8529_1_8

omit g in
@[reducible] noncomputable def ec48127_8529_1_324 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec48127_8529_1_232

omit g in
@[reducible] noncomputable def ec48127_8529_1_327 :
    Nat :=
  ec48127_8529_1_212 ec48127_8529_1_33

omit g in
@[reducible] noncomputable def ec48127_8529_1_334 :
    Nat :=
  ec48127_8529_1_206 ec48127_8529_1_47

omit g in
@[reducible] noncomputable def ec48127_8529_1_340 :
    Nat :=
  Nat.add ec48127_8529_1_307 (nat_lit 0)

omit g in
@[reducible] noncomputable def ec48127_8529_1_343 :
    Nat :=
  ec48127_8529_1_212 ec48127_8529_1_71

omit g in
@[reducible] noncomputable def ec48127_8529_1_345 :
    Nat :=
  ec48127_8529_1_213 ec48127_8529_1_71

omit g in
@[reducible] noncomputable def ec48127_8529_1_349 :
    Nat :=
  ec48127_8529_1_216 ec48127_8529_1_47

omit g in
@[reducible] noncomputable def ec48127_8529_1_352 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99999999551)) ec48127_8529_1_299

omit g in
@[reducible] noncomputable def ec48127_8529_1_359 :
    Nat :=
  Nat.mul (nat_lit 64) ec48127_8529_1_349

omit g in
@[reducible] noncomputable def ec48127_8529_1_360 :
    Nat :=
  ec48127_8529_1_212 ec48127_8529_1_106

omit g in
@[reducible] noncomputable def ec48127_8529_1_362 :
    Nat :=
  ec48127_8529_1_216 ec48127_8529_1_118

omit g in
@[reducible] noncomputable def ec48127_8529_1_363 :
    Nat :=
  Nat.mul (nat_lit 10) ec48127_8529_1_334

omit g in
@[reducible] noncomputable def ec48127_8529_1_367 :
    Nat :=
  ec48127_8529_1_213 ec48127_8529_1_106

omit g in
@[reducible] noncomputable def ec48127_8529_1_371 :
    Nat :=
  ec48127_8529_1_10 ec48127_8529_1_340

omit g in
@[reducible] noncomputable def ec48127_8529_1_376 :
    Nat :=
  Nat.add (nat_lit 0) ec48127_8529_1_360

omit g in
@[reducible] noncomputable def ec48127_8529_1_382 :
    Nat :=
  Nat.add ec48127_8529_1_158 ec48127_8529_1_179

omit g in
@[reducible] noncomputable def ec48127_8529_1_449 :
    Nat :=
  Nat.add ec48127_8529_1_291 ec48127_8529_1_343

omit g in
@[reducible] noncomputable def ec48127_8529_1_457 :
    Nat :=
  Nat.add ec48127_8529_1_363 ec48127_8529_1_289

omit g in
@[reducible] noncomputable def ec48127_8529_1_458 :
    Nat :=
  Nat.add ec48127_8529_1_324 ec48127_8529_1_362

omit g in
@[reducible] noncomputable def ec48127_8529_1_477 :
    Nat :=
  Nat.add ec48127_8529_1_345 ec48127_8529_1_367

omit g in
@[reducible] noncomputable def ec48127_8529_1_481 :
    Nat :=
  ec48127_8529_1_10 ec48127_8529_1_458

omit g in
@[reducible] noncomputable def ec48127_8529_1_483 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec48127_8529_1_457

omit g in
theorem ec48127_8529_1_580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505 ec48127_8529_1_72 ec48127_8529_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505

omit g in
theorem ec48127_8529_1_584 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505

omit g in
theorem ec48127_8529_1_587 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505

omit g in
theorem ec48127_8529_1_593 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_589 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec48127_8529_1_589

omit g in
theorem ec48127_8529_1_599 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48127_8529_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_8529_1_589

omit g in
@[reducible] noncomputable def ec48127_8529_1_605 :
    Nat :=
  Nat.add ec48127_8529_1_477 ec48127_8529_1_327

omit g in
@[reducible] noncomputable def ec48127_8529_1_630 :
    Nat :=
  Nat.add ec48127_8529_1_481 ec48127_8529_1_352

omit g in
@[reducible] noncomputable def ec48127_8529_1_645 :
    Nat :=
  Nat.add ec48127_8529_1_371 ec48127_8529_1_483

omit g in
theorem ec48127_8529_1_700 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639

omit g in
theorem ec48127_8529_1_706 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639

omit g in
theorem ec48127_8529_1_709 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639 ec48127_8529_1_75 ec48127_8529_1_639 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639

omit g in
theorem ec48127_8529_1_732 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J)

omit g in
theorem ec48127_8529_1_733 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_164 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J)

omit g in
theorem ec48127_8529_1_736 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_164 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J)

omit g in
theorem ec48127_8529_1_738 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J) ec48127_8529_1_164 (ec48127_8529_1_627 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J)

omit g in
theorem ec48127_8529_1_756 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_735 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_735 K J) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_735 K J) (Nat.add k l) Bool.false :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_8529_1_735 K J)

omit g in
theorem ec48127_8529_1_757 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_735 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_735 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_735 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_735 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_770 :
    Nat :=
  Nat.add ec48127_8529_1_376 ec48127_8529_1_605

omit g in
theorem ec48127_8529_1_804 :
    ∀ (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K) ec48127_8529_1_115 (ec48127_8529_1_783 B K) :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 88) ec48127_8529_1_115 (ec48127_8529_1_783 B K)

omit g in
theorem ec48127_8529_1_817 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J) d t :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J)

omit g in
theorem ec48127_8529_1_819 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_191 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J)

omit g in
theorem ec48127_8529_1_820 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J) ec48127_8529_1_191 (ec48127_8529_1_787 K J) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J)

omit g in
theorem ec48127_8529_1_821 :
    ∀ (K J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_191 d) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J)

omit g in
theorem ec48127_8529_1_823 :
    ∀ (K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_818 K J) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_818 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_818 K J)

omit g in
theorem ec48127_8529_1_825 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_818 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_818 K J) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_818 K J) (Nat.add k l) Bool.false :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_8529_1_818 K J)

omit g in
theorem ec48127_8529_1_826 :
    ∀ (K J : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_818 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_818 K J) (Nat.mul (Nat.succ n) k) s :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_818 K J)

omit g in
theorem ec48127_8529_1_827 :
    ∀ (K J : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_818 K J) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_818 K J) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_818 K J) (Nat.add k l) (Bool.or s t) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_818 K J)

omit g in
theorem ec48127_8529_1_829 :
    ∀ (K J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_818 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_818 K J) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_818 K J) (Nat.add k l) Bool.true :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec48127_8529_1_818 K J)

omit g in
theorem ec48127_8529_1_831 :
    ∀ (K J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_818 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_818 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_818 K J)

omit g in
theorem ec48127_8529_1_897 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505 ec48127_8529_1_39 ec48127_8529_1_226 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505 ec48127_8529_1_39 ec48127_8529_1_395 ec48127_8529_1_226 ec48127_8529_1_580

omit g in
theorem ec48127_8529_1_951 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639 ec48127_8529_1_21 ec48127_8529_1_220 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639 ec48127_8529_1_21 ec48127_8529_1_497 ec48127_8529_1_220 ec48127_8529_1_709

omit g in
theorem ec48127_8529_1_953 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J) ec48127_8529_1_106 (ec48127_8529_1_530 K J) :=
  fun (K J : Real) ↦ ec48127_8529_1_732 K J ec48127_8529_1_106 (ec48127_8529_1_27 J) (ec48127_8529_1_530 K J) (ec48127_8529_1_738 K J)

omit g in
theorem ec48127_8529_1_990 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J) ec48127_8529_1_118 ec48127_8529_1_642 :=
  fun (K J : Real) ↦ ec48127_8529_1_817 K J ec48127_8529_1_118 (ec48127_8529_1_283 K J) ec48127_8529_1_642 (ec48127_8529_1_820 K J)

omit g in
theorem ec48127_8529_1_1001 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J) ec48127_8529_1_71 (ec48127_8529_1_442 K J) :=
  fun (K J : Real) ↦ ec48127_8529_1_732 K J ec48127_8529_1_71 (ec48127_8529_1_42 K) (ec48127_8529_1_442 K J) (ec48127_8529_1_953 K J)

omit g in
theorem ec48127_8529_1_1028 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J) ec48127_8529_1_33 ec48127_8529_1_244 :=
  fun (K J : Real) ↦ ec48127_8529_1_732 K J ec48127_8529_1_33 (ec48127_8529_1_283 K J) ec48127_8529_1_244 (ec48127_8529_1_1001 K J)

omit g in
theorem ec48127_8529_1_1030 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J) ec48127_8529_1_47 ec48127_8529_1_412 :=
  fun (K J : Real) ↦ ec48127_8529_1_817 K J ec48127_8529_1_47 ec48127_8529_1_395 ec48127_8529_1_412 (ec48127_8529_1_990 K J)

omit g in
theorem ec48127_8529_1_1045 :
    ∀ (K J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J) ec48127_8529_1_8 ec48127_8529_1_269 :=
  fun (K J : Real) ↦ ec48127_8529_1_817 K J ec48127_8529_1_8 ec48127_8529_1_146 ec48127_8529_1_269 (ec48127_8529_1_1030 K J)

omit g in
theorem ec48127_8529_1_1055 :
    ∀ (K J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J)) ec48127_8529_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_191 (nat_lit 1)) :=
  fun (K J : Real) ↦ ec48127_8529_1_819 K J (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec48127_8529_1_1045 K J)

omit g in
theorem ec48127_8529_1_1066 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_1061 B K H a J i)

omit g in
theorem ec48127_8529_1_1070 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_1061 B K H a J i)

omit g in
theorem ec48127_8529_1_1088 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1089 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ n) k) s :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec48127_8529_1_1078 B K H a J i)

omit g in
theorem ec48127_8529_1_1090 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_1078 B K H a J i)

omit g in
theorem ec48127_8529_1_1091 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_8529_1_1078 B K H a J i)

omit g in
theorem ec48127_8529_1_1092 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1093 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_1078 B K H a J i)

omit g in
theorem ec48127_8529_1_1094 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add k l) (Bool.or s t) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1095 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_8529_1_1078 B K H a J i)

omit g in
theorem ec48127_8529_1_1096 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1097 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_1078 B K H a J i)

omit g in
theorem ec48127_8529_1_1098 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_8529_1_1078 B K H a J i)

omit g in
theorem ec48127_8529_1_1100 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1102 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1104 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_8529_1_1078 B K H a J i)

omit g in
theorem ec48127_8529_1_1106 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add k l) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec48127_8529_1_1079 B K H a J i)

omit g in
theorem ec48127_8529_1_1109 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_91 ec48127_8529_1_504 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_8529_1_91) (Nat.mul n ec48127_8529_1_504) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1090 B K H a J i ec48127_8529_1_91 ec48127_8529_1_504

omit g in
theorem ec48127_8529_1_1110 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_91 ec48127_8529_1_506 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec48127_8529_1_91) (Nat.mul n ec48127_8529_1_506) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1100 B K H a J i ec48127_8529_1_91 ec48127_8529_1_506

omit g in
theorem ec48127_8529_1_1118 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_497 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec48127_8529_1_75 ec48127_8529_1_639 (Nat.add ec48127_8529_1_287 ec48127_8529_1_382) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_497 (nat_lit 0) (ec48127_8529_1_82 ec48127_8529_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec48127_8529_1_704) (ec48127_8529_1_706 ec48127_8529_1_21 ec48127_8529_1_497 ec48127_8529_1_220 ec48127_8529_1_709) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec48127_8529_1_704 ec48127_8529_1_287 ec48127_8529_1_382 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec48127_8529_1_704 ec48127_8529_1_184 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_8529_1_704 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 (nat_lit 0) ec48127_8529_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec48127_8529_1_704) (ec48127_8529_1_700 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_8529_1_951) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec48127_8529_1_704 ec48127_8529_1_156 ec48127_8529_1_497 ec48127_8529_1_158 ec48127_8529_1_179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec48127_8529_1_704 ec48127_8529_1_91 ec48127_8529_1_114 (nat_lit 10000000000) (ec48127_8529_1_706 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec48127_8529_1_951)) (ec48127_8529_1_700 ec48127_8529_1_21 ec48127_8529_1_497 ec48127_8529_1_220 ec48127_8529_1_709) ec48127_8529_1_802))

omit g in
theorem ec48127_8529_1_1119 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_497 B ec48127_8529_1_1118 (ec48127_8529_1_66 B K H g)

omit g in
theorem ec48127_8529_1_1120 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false B).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B (ec48127_8529_1_1119 B K H g))

omit g in
theorem ec48127_8529_1_1121 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B K (ec48127_8529_1_1119 B K H g) (ec48127_8529_1_74 B K H g)

omit g in
theorem ec48127_8529_1_1127 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec48127_8529_1_46 B K).1 (ec48127_8529_1_1121 B K H g) (ec48127_8529_1_1119 B K H g)

omit g in
theorem ec48127_8529_1_1128 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) K B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (ec48127_8529_1_46 B K).2.2.2.2.2.2.2.2.2.2.1 (ec48127_8529_1_1127 B K H g)

omit g in
theorem ec48127_8529_1_1144 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (ec48127_8529_1_30 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_488 ec48127_8529_1_397) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1060 B K H a J i ec48127_8529_1_397 (ec48127_8529_1_30 K) (ec48127_8529_1_1009 B K J) (ec48127_8529_1_1140 B K H a J i)

omit g in
theorem ec48127_8529_1_1148 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_404 ec48127_8529_1_600 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_242 B K) ec48127_8529_1_404) (Nat.add ec48127_8529_1_662 ec48127_8529_1_600) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1069 B K H a J i (ec48127_8529_1_242 B K) ec48127_8529_1_404 ec48127_8529_1_662 ec48127_8529_1_600 (ec48127_8529_1_1060 B K H a J i ec48127_8529_1_381 (ec48127_8529_1_242 B K) (ec48127_8529_1_1000 B K J) (ec48127_8529_1_1143 B K H a J i))

omit g in
theorem ec48127_8529_1_1151 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (ec48127_8529_1_720 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 ec48127_8529_1_383) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i ec48127_8529_1_383 (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_1002 B K H a J i) (ec48127_8529_1_1146 B K H a J i)

omit g in
theorem ec48127_8529_1_1152 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (ec48127_8529_1_720 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 ec48127_8529_1_386) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i ec48127_8529_1_386 (ec48127_8529_1_720 B K H a J i) (ec48127_8529_1_1003 B K H a J i) (ec48127_8529_1_1145 B K H a J i)

omit g in
theorem ec48127_8529_1_1155 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (ec48127_8529_1_105 B K) ec48127_8529_1_892 → @Eq.{1} Real (ec48127_8529_1_242 B K) (ec48127_8529_1_105 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_667 ec48127_8529_1_892) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1073 B K H a J i (ec48127_8529_1_242 B K) (ec48127_8529_1_105 B K) ec48127_8529_1_667 ec48127_8529_1_892 (ec48127_8529_1_1064 B K H a J i ec48127_8529_1_381 (ec48127_8529_1_242 B K) (ec48127_8529_1_1000 B K J) (ec48127_8529_1_1143 B K H a J i))

omit g in
theorem ec48127_8529_1_1157 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65532000124517700) ec48127_8529_1_488 (ec48127_8529_1_1056 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_413 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_488 ec48127_8529_1_356) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1064 B K H a J i ec48127_8529_1_356 (ec48127_8529_1_413 B K) (ec48127_8529_1_984 B K J) (ec48127_8529_1_1147 B K H a J i)

omit g in
theorem ec48127_8529_1_1163 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (ec48127_8529_1_490 B K) ec48127_8529_1_867 → @LE.le.{0} Real Real.instLE (ec48127_8529_1_413 B K) (ec48127_8529_1_490 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_653 ec48127_8529_1_867) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1068 B K H a J i (ec48127_8529_1_413 B K) (ec48127_8529_1_490 B K) ec48127_8529_1_653 ec48127_8529_1_867 (ec48127_8529_1_1157 B K H a J i)

omit g in
theorem ec48127_8529_1_1168 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_413 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 ec48127_8529_1_355) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i ec48127_8529_1_355 (ec48127_8529_1_413 B K) (ec48127_8529_1_987 B K H a J i) (ec48127_8529_1_1153 B K H a J i)

omit g in
theorem ec48127_8529_1_1169 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (ec48127_8529_1_413 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 ec48127_8529_1_365) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i ec48127_8529_1_365 (ec48127_8529_1_413 B K) (ec48127_8529_1_988 B K H a J i) (ec48127_8529_1_1149 B K H a J i)

omit g in
theorem ec48127_8529_1_1171 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (ec48127_8529_1_413 B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 ec48127_8529_1_355) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i ec48127_8529_1_355 (ec48127_8529_1_413 B K) (ec48127_8529_1_987 B K H a J i) (ec48127_8529_1_1153 B K H a J i)

omit g in
theorem ec48127_8529_1_1172 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_413 B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 ec48127_8529_1_365) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i ec48127_8529_1_365 (ec48127_8529_1_413 B K) (ec48127_8529_1_988 B K H a J i) (ec48127_8529_1_1149 B K H a J i)

omit g in
theorem ec48127_8529_1_1175 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT ec48127_8529_1_471 (ec48127_8529_1_283 K J) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400000002640) ec48127_8529_1_191 (ec48127_8529_1_787 K J) (Nat.add ec48127_8529_1_645 ec48127_8529_1_630) ec48127_8529_1_471 (ec48127_8529_1_283 K J) (Nat.add ec48127_8529_1_297 ec48127_8529_1_359) (ec48127_8529_1_206 ec48127_8529_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec48127_8529_1_818 K J) ec48127_8529_1_146 ec48127_8529_1_399 ec48127_8529_1_297 ec48127_8529_1_359 (ec48127_8529_1_819 K J ec48127_8529_1_8 ec48127_8529_1_146 ec48127_8529_1_269 (ec48127_8529_1_1030 K J)) (ec48127_8529_1_823 K J ec48127_8529_1_395 ec48127_8529_1_349 (nat_lit 64) (ec48127_8529_1_819 K J ec48127_8529_1_47 ec48127_8529_1_395 ec48127_8529_1_412 (ec48127_8529_1_990 K J)))) (ec48127_8529_1_821 K J ec48127_8529_1_118 (ec48127_8529_1_283 K J) ec48127_8529_1_642 (ec48127_8529_1_820 K J)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (ec48127_8529_1_827 K J ec48127_8529_1_645 ec48127_8529_1_630 Bool.true Bool.true (ec48127_8529_1_827 K J ec48127_8529_1_371 ec48127_8529_1_483 Bool.false Bool.true (ec48127_8529_1_826 K J ec48127_8529_1_340 Bool.false (nat_lit 9) (ec48127_8529_1_825 K J ec48127_8529_1_146 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_307 (nat_lit 0) (ec48127_8529_1_821 K J ec48127_8529_1_8 ec48127_8529_1_146 ec48127_8529_1_269 (ec48127_8529_1_1030 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec48127_8529_1_818 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec48127_8529_1_146 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec48127_8529_1_826 K J ec48127_8529_1_457 Bool.true (nat_lit 63) (ec48127_8529_1_829 K J ec48127_8529_1_410 ec48127_8529_1_140 ec48127_8529_1_363 ec48127_8529_1_289 (ec48127_8529_1_831 K J ec48127_8529_1_395 ec48127_8529_1_334 (nat_lit 10) (ec48127_8529_1_821 K J ec48127_8529_1_47 ec48127_8529_1_395 ec48127_8529_1_412 (ec48127_8529_1_990 K J))) (ec48127_8529_1_823 K J ec48127_8529_1_91 ec48127_8529_1_276 (nat_lit 7) (ec48127_8529_1_1055 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec48127_8529_1_72 ec48127_8529_1_505 (Nat.add ec48127_8529_1_255 ec48127_8529_1_188) ec48127_8529_1_410 ec48127_8529_1_140 (Nat.mul (nat_lit 10) ec48127_8529_1_157) (Nat.mul (nat_lit 7) ec48127_8529_1_119) (ec48127_8529_1_593 ec48127_8529_1_395 ec48127_8529_1_157 (nat_lit 10) (ec48127_8529_1_587 ec48127_8529_1_39 ec48127_8529_1_395 ec48127_8529_1_226 ec48127_8529_1_580)) (ec48127_8529_1_599 ec48127_8529_1_91 ec48127_8529_1_119 (nat_lit 7) (ec48127_8529_1_584 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48127_8529_1_897)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec48127_8529_1_589 ec48127_8529_1_402 ec48127_8529_1_136 ec48127_8529_1_255 ec48127_8529_1_188 (ec48127_8529_1_599 ec48127_8529_1_395 ec48127_8529_1_169 (nat_lit 100) (ec48127_8529_1_584 ec48127_8529_1_39 ec48127_8529_1_395 ec48127_8529_1_226 ec48127_8529_1_580)) (ec48127_8529_1_593 ec48127_8529_1_91 ec48127_8529_1_121 (nat_lit 70) (ec48127_8529_1_587 (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48127_8529_1_897)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec48127_8529_1_827 K J ec48127_8529_1_481 ec48127_8529_1_352 Bool.false Bool.true (ec48127_8529_1_826 K J ec48127_8529_1_458 Bool.false (nat_lit 9) (ec48127_8529_1_825 K J ec48127_8529_1_156 (ec48127_8529_1_283 K J) ec48127_8529_1_324 ec48127_8529_1_362 (ec48127_8529_1_831 K J ec48127_8529_1_91 ec48127_8529_1_232 (nat_lit 10000000000) (ec48127_8529_1_821 K J (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640)) (ec48127_8529_1_1045 K J))) (ec48127_8529_1_819 K J ec48127_8529_1_118 (ec48127_8529_1_283 K J) ec48127_8529_1_642 (ec48127_8529_1_820 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40000000012) ec48127_8529_1_164 (ec48127_8529_1_627 K J) (Nat.add ec48127_8529_1_449 ec48127_8529_1_770) ec48127_8529_1_156 (ec48127_8529_1_283 K J) (Nat.mul (nat_lit 10000000000) ec48127_8529_1_246) (ec48127_8529_1_213 ec48127_8529_1_33) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec48127_8529_1_735 K J) ec48127_8529_1_91 ec48127_8529_1_246 (nat_lit 10000000000) (ec48127_8529_1_736 K J (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000012)) (ec48127_8529_1_1028 K J))) (ec48127_8529_1_733 K J ec48127_8529_1_33 (ec48127_8529_1_283 K J) ec48127_8529_1_244 (ec48127_8529_1_1001 K J)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec48127_8529_1_757 K J ec48127_8529_1_449 ec48127_8529_1_770 Bool.false Bool.false (ec48127_8529_1_756 K J ec48127_8529_1_156 (ec48127_8529_1_42 K) ec48127_8529_1_291 ec48127_8529_1_343 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec48127_8529_1_735 K J) ec48127_8529_1_91 ec48127_8529_1_248 (nat_lit 10000000000) (ec48127_8529_1_733 K J (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000012)) (ec48127_8529_1_1028 K J))) (ec48127_8529_1_736 K J ec48127_8529_1_71 (ec48127_8529_1_42 K) (ec48127_8529_1_442 K J) (ec48127_8529_1_953 K J)) (ec48127_8529_1_159 K (ec48127_8529_1_42 K) (ec48127_8529_1_159 B K (ec48127_8529_1_159 ec48127_8529_1_497 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec48127_8529_1_497 ec48127_8529_1_156 ec48127_8529_1_802) (ec48127_8529_1_66 B K H g)) (ec48127_8529_1_74 B K H g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec48127_8529_1_42 K) K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false K).2))) (ec48127_8529_1_757 K J ec48127_8529_1_376 ec48127_8529_1_605 Bool.false Bool.false (ec48127_8529_1_756 K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48127_8529_1_27 J) (nat_lit 0) ec48127_8529_1_360 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_8529_1_735 K J)) (ec48127_8529_1_736 K J ec48127_8529_1_106 (ec48127_8529_1_27 J) (ec48127_8529_1_530 K J) (ec48127_8529_1_738 K J)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_146 (ec48127_8529_1_27 J) ec48127_8529_1_286 (ec48127_8529_1_270 J hJ))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec48127_8529_1_735 K J) (ec48127_8529_1_144 K J) (ec48127_8529_1_283 K J) ec48127_8529_1_477 ec48127_8529_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_8529_1_735 K J) (ec48127_8529_1_42 K) (ec48127_8529_1_27 J) ec48127_8529_1_345 ec48127_8529_1_367 (ec48127_8529_1_733 K J ec48127_8529_1_71 (ec48127_8529_1_42 K) (ec48127_8529_1_442 K J) (ec48127_8529_1_953 K J)) (ec48127_8529_1_733 K J ec48127_8529_1_106 (ec48127_8529_1_27 J) (ec48127_8529_1_530 K J) (ec48127_8529_1_738 K J))) (ec48127_8529_1_736 K J ec48127_8529_1_33 (ec48127_8529_1_283 K J) ec48127_8529_1_244 (ec48127_8529_1_1001 K J)) (ec48127_8529_1_453 K J hJ))))))) (ec48127_8529_1_826 K J ec48127_8529_1_299 Bool.true (nat_lit 99999999551) (ec48127_8529_1_829 K J OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 (nat_lit 0) ec48127_8529_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec48127_8529_1_818 K J)) (ec48127_8529_1_1055 K J) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

omit g in
theorem ec48127_8529_1_1176 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_8529_1_207 K J) ec48127_8529_1_148 → False :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48127_8529_1_207 K J) ec48127_8529_1_148) (ec48127_8529_1_283 K J) ec48127_8529_1_471 (ec48127_8529_1_60 (nat_lit 64) (ec48127_8529_1_207 K J) ec48127_8529_1_91 (ec48127_8529_1_384 K J hJ)) (ec48127_8529_1_1175 B K H g J hJ)

omit g in
theorem ec48127_8529_1_1177 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT ec48127_8529_1_148 (ec48127_8529_1_207 K J) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec48127_8529_1_207 K J) ec48127_8529_1_148 (ec48127_8529_1_1176 B K H g J hJ)

omit g in
theorem ec48127_8529_1_1183 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_720 B K H a J i) ec48127_8529_1_661 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_413 B K) (ec48127_8529_1_720 B K H a J i)) (Nat.add ec48127_8529_1_651 ec48127_8529_1_661) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1092 B K H a J i (ec48127_8529_1_413 B K) (ec48127_8529_1_720 B K H a J i) ec48127_8529_1_651 ec48127_8529_1_661 (ec48127_8529_1_1171 B K H a J i)

omit g in
theorem ec48127_8529_1_1184 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_720 B K H a J i) ec48127_8529_1_660 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_413 B K) (ec48127_8529_1_720 B K H a J i)) (Nat.add ec48127_8529_1_647 ec48127_8529_1_660) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1091 B K H a J i (ec48127_8529_1_413 B K) (ec48127_8529_1_720 B K H a J i) ec48127_8529_1_647 ec48127_8529_1_660 (ec48127_8529_1_1169 B K H a J i)

omit g in
theorem ec48127_8529_1_1185 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_490 B K) ec48127_8529_1_868 → @LE.le.{0} Real Real.instLE (ec48127_8529_1_413 B K) (ec48127_8529_1_490 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_646 ec48127_8529_1_868) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1104 B K H a J i (ec48127_8529_1_413 B K) (ec48127_8529_1_490 B K) ec48127_8529_1_646 ec48127_8529_1_868 (ec48127_8529_1_1172 B K H a J i)

omit g in
theorem ec48127_8529_1_1186 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_490 B K) ec48127_8529_1_869 → @LE.le.{0} Real Real.instLE (ec48127_8529_1_413 B K) (ec48127_8529_1_490 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_648 ec48127_8529_1_869) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1106 B K H a J i (ec48127_8529_1_413 B K) (ec48127_8529_1_490 B K) ec48127_8529_1_648 ec48127_8529_1_869 (ec48127_8529_1_1168 B K H a J i)

omit g in
theorem ec48127_8529_1_1188 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_849 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 ec48127_8529_1_341) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i ec48127_8529_1_341 (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_902 B K J) (ec48127_8529_1_1170 B K H a J i)

omit g in
theorem ec48127_8529_1_1190 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48127_8529_1_849 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 ec48127_8529_1_344) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i ec48127_8529_1_344 (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_899 B K J) (ec48127_8529_1_1167 B K H a J i)

omit g in
theorem ec48127_8529_1_1200 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (ec48127_8529_1_207 K J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 ec48127_8529_1_301) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i ec48127_8529_1_301 (ec48127_8529_1_207 K J) (ec48127_8529_1_864 B K J) (ec48127_8529_1_1187 B K H a J i)

omit g in
theorem ec48127_8529_1_1207 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_832 B K H a J i) ec48127_8529_1_878 → @Eq.{1} Real (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_832 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_628 ec48127_8529_1_878) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1095 B K H a J i (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_832 B K H a J i) ec48127_8529_1_628 ec48127_8529_1_878 (ec48127_8529_1_1190 B K H a J i)

omit g in
theorem ec48127_8529_1_1208 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_832 B K H a J i) ec48127_8529_1_880 → @Eq.{1} Real (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_832 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_629 ec48127_8529_1_880) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1096 B K H a J i (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_832 B K H a J i) ec48127_8529_1_629 ec48127_8529_1_880 (ec48127_8529_1_1188 B K H a J i)

omit g in
theorem ec48127_8529_1_1219 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_267 (ec48127_8529_1_792 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_267 (ec48127_8529_1_310 K J) (ec48127_8529_1_792 B K) (ec48127_8529_1_1201 B K H a J i)

omit g in
theorem ec48127_8529_1_1221 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_254 (ec48127_8529_1_797 B K) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_254 (ec48127_8529_1_310 K J) (ec48127_8529_1_797 B K) (ec48127_8529_1_1205 B K H a J i)

omit g in
theorem ec48127_8529_1_1238 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_198 (ec48127_8529_1_734 B) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_198 K (ec48127_8529_1_734 B) (ec48127_8529_1_1219 B K H a J i)

omit g in
theorem ec48127_8529_1_1239 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_199 (ec48127_8529_1_737 B) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_199 K (ec48127_8529_1_737 B) (ec48127_8529_1_1221 B K H a J i)

omit g in
theorem ec48127_8529_1_1242 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_849 B K H a J i) ec48127_8529_1_632 → @LT.lt.{0} Real Real.instLT (ec48127_8529_1_310 K J) (ec48127_8529_1_849 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_606 ec48127_8529_1_632) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1105 B K H a J i (ec48127_8529_1_310 K J) (ec48127_8529_1_849 B K H a J i) ec48127_8529_1_606 ec48127_8529_1_632 (ec48127_8529_1_1222 B K H a J i)

omit g in
theorem ec48127_8529_1_1250 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 ec48127_8529_1_111) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i ec48127_8529_1_111 B ec48127_8529_1_637 (ec48127_8529_1_1238 B K H a J i)

omit g in
theorem ec48127_8529_1_1251 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_111 ec48127_8529_1_637 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_111 B ec48127_8529_1_637 (ec48127_8529_1_1238 B K H a J i)

omit g in
theorem ec48127_8529_1_1254 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_112 ec48127_8529_1_636 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_112 B ec48127_8529_1_636 (ec48127_8529_1_1239 B K H a J i)

omit g in
theorem ec48127_8529_1_1255 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 ec48127_8529_1_112) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i ec48127_8529_1_112 B ec48127_8529_1_636 (ec48127_8529_1_1239 B K H a J i)

omit g in
theorem ec48127_8529_1_1261 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_283 K J) (ec48127_8529_1_144 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_912 ec48127_8529_1_743) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1098 B K H a J i (ec48127_8529_1_144 K J) (ec48127_8529_1_283 K J) ec48127_8529_1_912 ec48127_8529_1_743 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_42 K) (ec48127_8529_1_27 J) ec48127_8529_1_764 ec48127_8529_1_771 (ec48127_8529_1_1082 B K H a J i ec48127_8529_1_450 (ec48127_8529_1_42 K) (ec48127_8529_1_1047 B K H a J i) (ec48127_8529_1_1130 B K H a J i)) (ec48127_8529_1_1082 B K H a J i ec48127_8529_1_459 (ec48127_8529_1_27 J) (ec48127_8529_1_1051 B K H a J i) (ec48127_8529_1_1125 B K H a J i))) (ec48127_8529_1_1085 B K H a J i ec48127_8529_1_428 (ec48127_8529_1_283 K J) (ec48127_8529_1_1042 B K H a J i) (ec48127_8529_1_1132 B K H a J i))

omit g in
theorem ec48127_8529_1_1262 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_283 K J) (ec48127_8529_1_144 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_911 ec48127_8529_1_753) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1102 B K H a J i (ec48127_8529_1_144 K J) (ec48127_8529_1_283 K J) ec48127_8529_1_911 ec48127_8529_1_753 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_42 K) (ec48127_8529_1_27 J) ec48127_8529_1_760 ec48127_8529_1_772 (ec48127_8529_1_1083 B K H a J i ec48127_8529_1_452 (ec48127_8529_1_42 K) (ec48127_8529_1_1046 B K H a J i) (ec48127_8529_1_1129 B K H a J i)) (ec48127_8529_1_1083 B K H a J i ec48127_8529_1_460 (ec48127_8529_1_27 J) (ec48127_8529_1_1050 B K H a J i) (ec48127_8529_1_1124 B K H a J i))) (ec48127_8529_1_1077 B K H a J i ec48127_8529_1_431 (ec48127_8529_1_283 K J) (ec48127_8529_1_1041 B K H a J i) (ec48127_8529_1_1133 B K H a J i))

omit g in
theorem ec48127_8529_1_1263 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_911 ec48127_8529_1_753) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1262 B K H a J i (ec48127_8529_1_453 K J hJ)

omit g in
theorem ec48127_8529_1_1264 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_912 ec48127_8529_1_743) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1261 B K H a J i (ec48127_8529_1_453 K J hJ)

omit g in
theorem ec48127_8529_1_1266 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_30 K) (ec48127_8529_1_6 B)) (Nat.add ec48127_8529_1_711 ec48127_8529_1_724) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1091 B K H a J i (ec48127_8529_1_30 K) (ec48127_8529_1_6 B) ec48127_8529_1_711 ec48127_8529_1_724 (ec48127_8529_1_1085 B K H a J i ec48127_8529_1_406 (ec48127_8529_1_30 K) (ec48127_8529_1_1031 B K H a J i) (ec48127_8529_1_1139 B K H a J i)) (ec48127_8529_1_1085 B K H a J i ec48127_8529_1_421 (ec48127_8529_1_6 B) (ec48127_8529_1_1036 B K H a J i) (ec48127_8529_1_1136 B K H a J i))

omit g in
theorem ec48127_8529_1_1267 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_30 K) (ec48127_8529_1_6 B)) (Nat.add ec48127_8529_1_698 ec48127_8529_1_729) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1092 B K H a J i (ec48127_8529_1_30 K) (ec48127_8529_1_6 B) ec48127_8529_1_698 ec48127_8529_1_729 (ec48127_8529_1_1077 B K H a J i ec48127_8529_1_409 (ec48127_8529_1_30 K) (ec48127_8529_1_1032 B K H a J i) (ec48127_8529_1_1138 B K H a J i)) (ec48127_8529_1_1077 B K H a J i ec48127_8529_1_415 (ec48127_8529_1_6 B) (ec48127_8529_1_1035 B K H a J i) (ec48127_8529_1_1135 B K H a J i))

omit g in
theorem ec48127_8529_1_1273 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_61 ec48127_8529_1_414 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_61 ec48127_8529_1_395 ec48127_8529_1_414 (ec48127_8529_1_1251 B K H a J i)

omit g in
theorem ec48127_8529_1_1275 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) ec48127_8529_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 ec48127_8529_1_62) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i ec48127_8529_1_62 ec48127_8529_1_395 ec48127_8529_1_411 (ec48127_8529_1_1254 B K H a J i)

omit g in
theorem ec48127_8529_1_1277 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_62 ec48127_8529_1_411 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_62 ec48127_8529_1_395 ec48127_8529_1_411 (ec48127_8529_1_1254 B K H a J i)

omit g in
theorem ec48127_8529_1_1278 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) ec48127_8529_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 ec48127_8529_1_61) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i ec48127_8529_1_61 ec48127_8529_1_395 ec48127_8529_1_414 (ec48127_8529_1_1251 B K H a J i)

omit g in
theorem ec48127_8529_1_1282 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_151 ec48127_8529_1_542 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_8529_1_151) (Nat.add ec48127_8529_1_571 ec48127_8529_1_542) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1091 B K H a J i B ec48127_8529_1_151 ec48127_8529_1_571 ec48127_8529_1_542 (ec48127_8529_1_1250 B K H a J i)

omit g in
theorem ec48127_8529_1_1283 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_151 ec48127_8529_1_543 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_8529_1_151) (Nat.add ec48127_8529_1_567 ec48127_8529_1_543) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1092 B K H a J i B ec48127_8529_1_151 ec48127_8529_1_567 ec48127_8529_1_543 (ec48127_8529_1_1255 B K H a J i)

omit g in
theorem ec48127_8529_1_1284 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_975) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_975 Bool.false (nat_lit 1638399) (ec48127_8529_1_1264 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1285 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_974) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_974 Bool.false (nat_lit 1638399) (ec48127_8529_1_1263 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1288 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_30 K) (ec48127_8529_1_6 B)) (Nat.add ec48127_8529_1_684 ec48127_8529_1_703) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1069 B K H a J i (ec48127_8529_1_30 K) (ec48127_8529_1_6 B) ec48127_8529_1_684 ec48127_8529_1_703 (ec48127_8529_1_1144 B K H a J i) (ec48127_8529_1_1060 B K H a J i ec48127_8529_1_407 (ec48127_8529_1_6 B) (ec48127_8529_1_1015 B K J) (ec48127_8529_1_1137 B K H a J i))

omit g in
theorem ec48127_8529_1_1294 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i) ec48127_8529_1_12 ec48127_8529_1_225 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1084 B K H a J i ec48127_8529_1_12 ec48127_8529_1_146 ec48127_8529_1_225 (ec48127_8529_1_1273 B K H a J i)

omit g in
theorem ec48127_8529_1_1295 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i) ec48127_8529_1_13 ec48127_8529_1_233 :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1086 B K H a J i ec48127_8529_1_13 ec48127_8529_1_146 ec48127_8529_1_233 (ec48127_8529_1_1277 B K H a J i)

omit g in
theorem ec48127_8529_1_1297 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_8529_1_395) (Nat.mul (nat_lit 1) ec48127_8529_1_558) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1090 B K H a J i ec48127_8529_1_395 ec48127_8529_1_558 (nat_lit 1) (ec48127_8529_1_1278 B K H a J i)

omit g in
theorem ec48127_8529_1_1299 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_8529_1_395) (Nat.mul (nat_lit 1) ec48127_8529_1_559) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1100 B K H a J i ec48127_8529_1_395 ec48127_8529_1_559 (nat_lit 1) (ec48127_8529_1_1275 B K H a J i)

omit g in
theorem ec48127_8529_1_1305 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_921 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_976 ec48127_8529_1_921) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_976 ec48127_8529_1_921 Bool.false Bool.true (ec48127_8529_1_1284 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1306 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_920 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_977 ec48127_8529_1_920) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_977 ec48127_8529_1_920 Bool.false Bool.true (ec48127_8529_1_1285 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1307 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_487 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1083 B K H a J i (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1980704061011934034615163289600)) (ec48127_8529_1_1295 B K H a J i)

omit g in
theorem ec48127_8529_1_1308 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) ec48127_8529_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3961408123868542474453762048000)) (ec48127_8529_1_1294 B K H a J i)

omit g in
theorem ec48127_8529_1_1309 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) ec48127_8529_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1980704061011934034615163289600)) (ec48127_8529_1_1295 B K H a J i)

omit g in
theorem ec48127_8529_1_1310 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec48127_8529_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48127_8529_1_491 (nat_lit 1)) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1082 B K H a J i (nat_lit 1) ec48127_8529_1_91 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3961408123868542474453762048000)) (ec48127_8529_1_1294 B K H a J i)

omit g in
theorem ec48127_8529_1_1326 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_8529_1_91) (Nat.mul (nat_lit 1048576) ec48127_8529_1_506) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1110 B K H a J i (nat_lit 1048576) (ec48127_8529_1_1309 B K H a J i)

omit g in
theorem ec48127_8529_1_1327 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48127_8529_1_91)) (Nat.mul (nat_lit 18446744073709551616) ec48127_8529_1_507) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1097 B K H a J i ec48127_8529_1_91 ec48127_8529_1_507 (nat_lit 18446744073709551616) (ec48127_8529_1_1310 B K H a J i)

omit g in
theorem ec48127_8529_1_1329 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48127_8529_1_91)) (Nat.mul (nat_lit 18446744073709551616) ec48127_8529_1_502) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1087 B K H a J i ec48127_8529_1_91 ec48127_8529_1_502 (nat_lit 18446744073709551616) (ec48127_8529_1_1307 B K H a J i)

omit g in
theorem ec48127_8529_1_1330 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_8529_1_91) (Nat.mul (nat_lit 1048576) ec48127_8529_1_504) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1109 B K H a J i (nat_lit 1048576) (ec48127_8529_1_1308 B K H a J i)

omit g in
theorem ec48127_8529_1_1348 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (ec48127_8529_1_207 K J) ec48127_8529_1_622 → @LT.lt.{0} Real Real.instLT ec48127_8529_1_148 (ec48127_8529_1_207 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_534 ec48127_8529_1_622) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1103 B K H a J i ec48127_8529_1_148 (ec48127_8529_1_207 K J) ec48127_8529_1_534 ec48127_8529_1_622 (ec48127_8529_1_1329 B K H a J i)

omit g in
theorem ec48127_8529_1_1349 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (ec48127_8529_1_207 K J) ec48127_8529_1_618 → @LT.lt.{0} Real Real.instLT ec48127_8529_1_148 (ec48127_8529_1_207 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_537 ec48127_8529_1_618) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1105 B K H a J i ec48127_8529_1_148 (ec48127_8529_1_207 K J) ec48127_8529_1_537 ec48127_8529_1_618 (ec48127_8529_1_1327 B K H a J i)

omit g in
theorem ec48127_8529_1_1375 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_413 B K) (ec48127_8529_1_720 B K H a J i)) (Nat.add ec48127_8529_1_647 ec48127_8529_1_660) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1184 B K H a J i (ec48127_8529_1_1151 B K H a J i)

omit g in
theorem ec48127_8529_1_1376 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_413 B K) (ec48127_8529_1_720 B K H a J i)) (Nat.add ec48127_8529_1_651 ec48127_8529_1_661) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1183 B K H a J i (ec48127_8529_1_1152 B K H a J i)

omit g in
theorem ec48127_8529_1_1389 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1061 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_242 B K) ec48127_8529_1_404) (Nat.add ec48127_8529_1_662 ec48127_8529_1_600) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1148 B K H a J i (ec48127_8529_1_1245 B K H a J i)

omit g in
theorem ec48127_8529_1_1394 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_242 B K) (ec48127_8529_1_105 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_688 ec48127_8529_1_895) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1096 B K H a J i (ec48127_8529_1_242 B K) (ec48127_8529_1_105 B K) ec48127_8529_1_688 ec48127_8529_1_895 (ec48127_8529_1_1083 B K H a J i ec48127_8529_1_394 (ec48127_8529_1_242 B K) (ec48127_8529_1_1025 B K H a J i) (ec48127_8529_1_1142 B K H a J i)) (ec48127_8529_1_1267 B K H a J i)

omit g in
theorem ec48127_8529_1_1395 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_242 B K) (ec48127_8529_1_105 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_686 ec48127_8529_1_894) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1095 B K H a J i (ec48127_8529_1_242 B K) (ec48127_8529_1_105 B K) ec48127_8529_1_686 ec48127_8529_1_894 (ec48127_8529_1_1082 B K H a J i ec48127_8529_1_396 (ec48127_8529_1_242 B K) (ec48127_8529_1_1024 B K H a J i) (ec48127_8529_1_1141 B K H a J i)) (ec48127_8529_1_1266 B K H a J i)

omit g in
theorem ec48127_8529_1_1399 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_310 K J) (ec48127_8529_1_849 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_606 ec48127_8529_1_632) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1242 B K H a J i (ec48127_8529_1_1189 B K H a J i)

omit g in
theorem ec48127_8529_1_1400 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_242 B K) ec48127_8529_1_404) (Nat.add ec48127_8529_1_682 ec48127_8529_1_573) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1091 B K H a J i (ec48127_8529_1_242 B K) ec48127_8529_1_404 ec48127_8529_1_682 ec48127_8529_1_573 (ec48127_8529_1_1085 B K H a J i ec48127_8529_1_396 (ec48127_8529_1_242 B K) (ec48127_8529_1_1024 B K H a J i) (ec48127_8529_1_1141 B K H a J i)) (ec48127_8529_1_1297 B K H a J i)

omit g in
theorem ec48127_8529_1_1401 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_242 B K) ec48127_8529_1_404) (Nat.add ec48127_8529_1_683 ec48127_8529_1_568) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1092 B K H a J i (ec48127_8529_1_242 B K) ec48127_8529_1_404 ec48127_8529_1_683 ec48127_8529_1_568 (ec48127_8529_1_1077 B K H a J i ec48127_8529_1_394 (ec48127_8529_1_242 B K) (ec48127_8529_1_1025 B K H a J i) (ec48127_8529_1_1142 B K H a J i)) (ec48127_8529_1_1299 B K H a J i)

omit g in
theorem ec48127_8529_1_1402 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_242 B K) (ec48127_8529_1_105 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_667 ec48127_8529_1_892) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1155 B K H a J i (ec48127_8529_1_1288 B K H a J i)

omit g in
theorem ec48127_8529_1_1409 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_686 ec48127_8529_1_894) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1395 B K H a J i (ec48127_8529_1_1128 B K H g)

omit g in
theorem ec48127_8529_1_1410 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_688 ec48127_8529_1_895) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1394 B K H a J i (ec48127_8529_1_1128 B K H g)

omit g in
theorem ec48127_8529_1_1414 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 53687091199)) ec48127_8529_1_962) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_962 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1410 B K H a g J i)

omit g in
theorem ec48127_8529_1_1415 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 53687091199)) ec48127_8529_1_963) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_963 Bool.false (nat_lit 53687091199) (ec48127_8529_1_1409 B K H a g J i)

omit g in
theorem ec48127_8529_1_1416 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_667 ec48127_8529_1_892) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1402 B K H a J i (ec48127_8529_1_1128 B K H g)

omit g in
theorem ec48127_8529_1_1422 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_954) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_954 Bool.false (nat_lit 1638399) (ec48127_8529_1_1416 B K H a g J i)

omit g in
theorem ec48127_8529_1_1424 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_993 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_967 ec48127_8529_1_993) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_967 ec48127_8529_1_993 Bool.false Bool.true (ec48127_8529_1_1415 B K H a g J i)

omit g in
theorem ec48127_8529_1_1425 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_992 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_966 ec48127_8529_1_992) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_966 ec48127_8529_1_992 Bool.false Bool.true (ec48127_8529_1_1414 B K H a g J i)

omit g in
theorem ec48127_8529_1_1431 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_956 ec48127_8529_1_936) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_956 ec48127_8529_1_936 Bool.false Bool.false (ec48127_8529_1_1422 B K H a g J i)

omit g in
theorem ec48127_8529_1_1432 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT ec48127_8529_1_148 (ec48127_8529_1_207 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_534 ec48127_8529_1_622) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1348 B K H a J i (ec48127_8529_1_1203 B K H a J i)

omit g in
theorem ec48127_8529_1_1435 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT ec48127_8529_1_148 (ec48127_8529_1_207 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_537 ec48127_8529_1_618) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1349 B K H a J i (ec48127_8529_1_1200 B K H a J i)

omit g in
theorem ec48127_8529_1_1443 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_8529_1_151) (Nat.add ec48127_8529_1_567 ec48127_8529_1_543) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1283 B K H a J i (ec48127_8529_1_1326 B K H a J i)

omit g in
theorem ec48127_8529_1_1444 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_8529_1_151) (Nat.add ec48127_8529_1_571 ec48127_8529_1_542) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1282 B K H a J i (ec48127_8529_1_1330 B K H a J i)

omit g in
theorem ec48127_8529_1_1447 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_832 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_629 ec48127_8529_1_880) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1208 B K H a J i (ec48127_8529_1_1376 B K H a J i)

omit g in
theorem ec48127_8529_1_1448 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @Eq.{1} Real (ec48127_8529_1_849 B K H a J i) (ec48127_8529_1_832 B K H a J i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_628 ec48127_8529_1_878) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1207 B K H a J i (ec48127_8529_1_1375 B K H a J i)

omit g in
theorem ec48127_8529_1_1454 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (ec48127_8529_1_413 B K) (ec48127_8529_1_490 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_653 ec48127_8529_1_867) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1163 B K H a J i (ec48127_8529_1_1389 B K H a J i)

omit g in
theorem ec48127_8529_1_1460 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (ec48127_8529_1_413 B K) (ec48127_8529_1_490 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_646 ec48127_8529_1_868) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1185 B K H a J i (ec48127_8529_1_1400 B K H a J i)

omit g in
theorem ec48127_8529_1_1461 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LE.le.{0} Real Real.instLE (ec48127_8529_1_413 B K) (ec48127_8529_1_490 B K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_648 ec48127_8529_1_869) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1186 B K H a J i (ec48127_8529_1_1401 B K H a J i)

omit g in
theorem ec48127_8529_1_1478 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_76 B) (ec48127_8529_1_211 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_758 ec48127_8529_1_814) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1105 B K H a J i (ec48127_8529_1_76 B) (ec48127_8529_1_211 B) ec48127_8529_1_758 ec48127_8529_1_814 (ec48127_8529_1_1097 B K H a J i (ec48127_8529_1_6 B) ec48127_8529_1_725 (nat_lit 65536) (ec48127_8529_1_1082 B K H a J i ec48127_8529_1_421 (ec48127_8529_1_6 B) (ec48127_8529_1_1036 B K H a J i) (ec48127_8529_1_1136 B K H a J i))) (ec48127_8529_1_1444 B K H a J i)

omit g in
theorem ec48127_8529_1_1479 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_76 B) (ec48127_8529_1_211 B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_747 ec48127_8529_1_816) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1103 B K H a J i (ec48127_8529_1_76 B) (ec48127_8529_1_211 B) ec48127_8529_1_747 ec48127_8529_1_816 (ec48127_8529_1_1087 B K H a J i (ec48127_8529_1_6 B) ec48127_8529_1_726 (nat_lit 65536) (ec48127_8529_1_1083 B K H a J i ec48127_8529_1_415 (ec48127_8529_1_6 B) (ec48127_8529_1_1035 B K H a J i) (ec48127_8529_1_1135 B K H a J i))) (ec48127_8529_1_1443 B K H a J i)

omit g in
theorem ec48127_8529_1_1485 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_534 ec48127_8529_1_622) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1432 B K H a J i (ec48127_8529_1_1177 B K H g J hJ)

omit g in
theorem ec48127_8529_1_1486 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_537 ec48127_8529_1_618) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1435 B K H a J i (ec48127_8529_1_1177 B K H g J hJ)

omit g in
theorem ec48127_8529_1_1488 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 26843545574)) ec48127_8529_1_848) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_848 Bool.true (nat_lit 26843545574) (ec48127_8529_1_1485 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1489 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 53687091174)) ec48127_8529_1_847) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_847 Bool.true (nat_lit 53687091174) (ec48127_8529_1_1486 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1490 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_758 ec48127_8529_1_814) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1478 B K H a J i (ec48127_8529_1_1120 B K H g)

omit g in
theorem ec48127_8529_1_1491 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_747 ec48127_8529_1_816) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1479 B K H a J i (ec48127_8529_1_1120 B K H g)

omit g in
theorem ec48127_8529_1_1496 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_938 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_854 ec48127_8529_1_938) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_854 ec48127_8529_1_938 Bool.true Bool.false (ec48127_8529_1_1488 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1497 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_940 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_853 ec48127_8529_1_940) (Bool.or Bool.true Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_853 ec48127_8529_1_940 Bool.true Bool.false (ec48127_8529_1_1489 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1498 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_8529_1_918) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_918 Bool.true (nat_lit 819199) (ec48127_8529_1_1491 B K H a g J i)

omit g in
theorem ec48127_8529_1_1499 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_8529_1_916) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_916 Bool.true (nat_lit 819199) (ec48127_8529_1_1490 B K H a g J i)

omit g in
theorem ec48127_8529_1_1536 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_976 ec48127_8529_1_921) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1305 B K H a J hJ i (ec48127_8529_1_1499 B K H a g J i)

omit g in
theorem ec48127_8529_1_1537 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_977 ec48127_8529_1_920) (Bool.or Bool.false Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1306 B K H a J hJ i (ec48127_8529_1_1498 B K H a g J i)

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_225 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_203

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_293 :
    Nat :=
  ec76064_2162_1_225 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_418 :
    Nat :=
  ec76064_2162_1_225 ec76064_2162_1_48

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_457 :
    Nat :=
  ec76064_2162_1_225 ec76064_2162_1_113

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_538 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_512

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_547 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_512

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_556 :
    Nat :=
  ec76064_2162_1_538 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_576 :
    Nat :=
  ec76064_2162_1_547 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_586 :
    Nat :=
  ec76064_2162_1_547 ec76064_2162_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_589 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_556

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_632 :
    Nat :=
  ec76064_2162_1_547 ec76064_2162_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_639 :
    Nat :=
  ec76064_2162_1_538 ec76064_2162_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_656 :
    Nat :=
  Nat.add ec76064_2162_1_457 ec76064_2162_1_293

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_665 :
    Nat :=
  ec76064_2162_1_538 ec76064_2162_1_186

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_673 :
    Nat :=
  ec76064_2162_1_547 ec76064_2162_1_186

omit [Fintype I] in
theorem ec76064_2162_1_679 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_109 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_689 :
    Nat :=
  ec76064_2162_1_538 ec76064_2162_1_305

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_698 :
    Nat :=
  ec76064_2162_1_547 ec76064_2162_1_305

omit [Fintype I] in
theorem ec76064_2162_1_699 :
    ∀ (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_683 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_683 R) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_683 R) (Nat.add k l) Bool.true :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_683 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_708 :
    Nat :=
  ec76064_2162_1_538 ec76064_2162_1_411

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_711 :
    Nat :=
  ec76064_2162_1_547 ec76064_2162_1_411

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_718 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_2162_1_698

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_741 :
    Nat :=
  ec76064_2162_1_538 ec76064_2162_1_467

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_742 :
    Nat :=
  ec76064_2162_1_547 ec76064_2162_1_467

omit [Fintype I] in
theorem ec76064_2162_1_851 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_743 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_743) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_178 d) :=
  ec76064_2162_1_311 ec76064_2162_1_743

omit [Fintype I] in
theorem ec76064_2162_1_856 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_743 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_743 d t :=
  ec76064_2162_1_303 ec76064_2162_1_743

omit [Fintype I] in
theorem ec76064_2162_1_857 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_743 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_743) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_178 d) :=
  ec76064_2162_1_259 ec76064_2162_1_743

omit [Fintype I] in
theorem ec76064_2162_1_862 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_858 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_858 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_858 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_2162_1_858

omit [Fintype I] in
theorem ec76064_2162_1_865 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_858 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_2162_1_858

omit [Fintype I] in
theorem ec76064_2162_1_885 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_766 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_766) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_178 d) :=
  ec76064_2162_1_311 ec76064_2162_1_766

omit [Fintype I] in
theorem ec76064_2162_1_888 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_766 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_766) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_178 d) :=
  ec76064_2162_1_259 ec76064_2162_1_766

omit [Fintype I] in
theorem ec76064_2162_1_909 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808

omit [Fintype I] in
theorem ec76064_2162_1_912 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808 ec76064_2162_1_102 ec76064_2162_1_808 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808

omit [Fintype I] in
theorem ec76064_2162_1_913 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_944 :
    Nat :=
  Nat.add ec76064_2162_1_718 ec76064_2162_1_556

omit [Fintype I] in
theorem ec76064_2162_1_951 :
    ∀ (M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M) d t :=
  fun (M : Real) ↦ ec76064_2162_1_300 (ec76064_2162_1_850 M)

omit [Fintype I] in
theorem ec76064_2162_1_955 :
    ∀ (M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_212 d) :=
  fun (M : Real) ↦ ec76064_2162_1_321 (ec76064_2162_1_850 M)

omit [Fintype I] in
theorem ec76064_2162_1_959 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_203 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R)

omit [Fintype I] in
theorem ec76064_2162_1_977 :
    ∀ (M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M) ec76064_2162_1_212 (ec76064_2162_1_850 M) :=
  fun (M : Real) ↦ ec76064_2162_1_271 (ec76064_2162_1_850 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_979 :
    Nat :=
  Nat.add ec76064_2162_1_742 ec76064_2162_1_576

omit [Fintype I] in
theorem ec76064_2162_1_983 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_212 d) :=
  fun (R : Real) ↦ ec76064_2162_1_321 (ec76064_2162_1_859 R)

omit [Fintype I] in
theorem ec76064_2162_1_990 :
    ∀ (M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_212 d) :=
  fun (M : Real) ↦ ec76064_2162_1_307 (ec76064_2162_1_850 M)

omit [Fintype I] in
theorem ec76064_2162_1_1007 :
    ∀ (M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_973 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_973 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_973 M)

omit [Fintype I] in
theorem ec76064_2162_1_1011 :
    ∀ (M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_973 M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_973 M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_973 M) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_973 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1017 :
    Nat :=
  Nat.add ec76064_2162_1_673 ec76064_2162_1_689

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1023 :
    Nat :=
  Nat.add ec76064_2162_1_708 ec76064_2162_1_639

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1044 :
    Nat :=
  ec76064_2162_1_51 ec76064_2162_1_1017

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1137 :
    Nat :=
  Nat.add ec76064_2162_1_711 ec76064_2162_1_741

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1243 :
    Nat :=
  Nat.add ec76064_2162_1_586 ec76064_2162_1_1023

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1250 :
    Nat :=
  Nat.add ec76064_2162_1_979 ec76064_2162_1_639

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1265 :
    Nat :=
  ec76064_2162_1_51 ec76064_2162_1_1243

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1266 :
    Nat :=
  ec76064_2162_1_51 ec76064_2162_1_1250

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1321 :
    Nat :=
  Nat.add ec76064_2162_1_1137 ec76064_2162_1_665

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1335 :
    Nat :=
  ec76064_2162_1_51 ec76064_2162_1_1321

omit [Fintype I] in
theorem ec76064_2162_1_1402 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_743 ec76064_2162_1_125 ec76064_2162_1_582 :=
  ec76064_2162_1_856 ec76064_2162_1_125 ec76064_2162_1_95 ec76064_2162_1_582 ec76064_2162_1_855

omit [Fintype I] in
theorem ec76064_2162_1_1450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808 ec76064_2162_1_8 ec76064_2162_1_256 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec76064_2162_1_102 ec76064_2162_1_808 ec76064_2162_1_8 ec76064_2162_1_634 ec76064_2162_1_256 ec76064_2162_1_912

omit [Fintype I] in
theorem ec76064_2162_1_1484 :
    ∀ (M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M) ec76064_2162_1_114 (ec76064_2162_1_550 M) :=
  fun (M : Real) ↦ ec76064_2162_1_951 M ec76064_2162_1_114 (ec76064_2162_1_490 M) (ec76064_2162_1_550 M) (ec76064_2162_1_977 M)

omit [Fintype I] in
theorem ec76064_2162_1_1492 :
    ∀ (M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M)) (ec76064_2162_1_490 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_212 ec76064_2162_1_114) :=
  fun (M : Real) ↦ ec76064_2162_1_990 M ec76064_2162_1_114 (ec76064_2162_1_490 M) (ec76064_2162_1_550 M) (ec76064_2162_1_977 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1525 :
    Nat :=
  Nat.add ec76064_2162_1_1044 ec76064_2162_1_1335

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1540 :
    Nat :=
  Nat.add ec76064_2162_1_1265 ec76064_2162_1_1266

omit [Fintype I] in
theorem ec76064_2162_1_1574 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_269 d) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1579 :
    ∀ (K b R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1573 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1581 :
    ∀ (K b R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) (Nat.add k l) (Bool.or s t) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1573 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1583 :
    ∀ (K b R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1573 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1589 :
    Nat :=
  Nat.add ec76064_2162_1_589 ec76064_2162_1_1525

omit [Fintype I] in
theorem ec76064_2162_1_1590 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_743 ec76064_2162_1_29 ec76064_2162_1_297 :=
  ec76064_2162_1_856 ec76064_2162_1_29 ec76064_2162_1_88 ec76064_2162_1_297 ec76064_2162_1_1402

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1652 :
    Nat :=
  Nat.add ec76064_2162_1_944 ec76064_2162_1_1540

omit [Fintype I] in
theorem ec76064_2162_1_1653 :
    ∀ (M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_212 ec76064_2162_1_46) :=
  fun (M : Real) ↦ ec76064_2162_1_955 M ec76064_2162_1_46 M ec76064_2162_1_351 (ec76064_2162_1_1484 M)

omit [Fintype I] in
theorem ec76064_2162_1_1654 :
    ∀ (M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M) ec76064_2162_1_46 ec76064_2162_1_351 :=
  fun (M : Real) ↦ ec76064_2162_1_951 M ec76064_2162_1_46 M ec76064_2162_1_351 (ec76064_2162_1_1484 M)

omit [Fintype I] in
theorem ec76064_2162_1_1655 :
    ∀ (M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M)) M (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_212 ec76064_2162_1_46) :=
  fun (M : Real) ↦ ec76064_2162_1_990 M ec76064_2162_1_46 M ec76064_2162_1_351 (ec76064_2162_1_1484 M)

omit [Fintype I] in
theorem ec76064_2162_1_1697 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1696 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1701 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1696 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1703 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1696 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1721 :
    ∀ (M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_212 (nat_lit 1)) :=
  fun (M : Real) ↦ ec76064_2162_1_990 M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec76064_2162_1_1654 M)

omit [Fintype I] in
theorem ec76064_2162_1_1722 :
    ∀ (M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_212 (nat_lit 1)) :=
  fun (M : Real) ↦ ec76064_2162_1_955 M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec76064_2162_1_1654 M)

omit [Fintype I] in
theorem ec76064_2162_1_1745 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_294 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1747 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1742 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1766 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) d t :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1767 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_512 d) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1768 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_512 d) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1770 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1771 :
    ∀ (K b R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1769 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1769 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1769 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1772 :
    ∀ (K b R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add k l) (Bool.or s t) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1769 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1773 :
    ∀ (K b R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1769 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1769 K b R) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add k l) Bool.false :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_2162_1_1769 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1774 :
    ∀ (K b R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1769 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1769 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1769 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_2162_1_1769 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1775 :
    ∀ (K b R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1769 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1776 :
    ∀ (K b R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1769 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1769 K b R) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add k l) Bool.false :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_1769 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1884 :
    ∀ (M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_973 M) (Nat.add ec76064_2162_1_485 ec76064_2162_1_647) Bool.false :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_2162_1_973 M) (ec76064_2162_1_490 M) (ec76064_2162_1_246 M) ec76064_2162_1_485 ec76064_2162_1_647 (ec76064_2162_1_955 M ec76064_2162_1_114 (ec76064_2162_1_490 M) (ec76064_2162_1_550 M) (ec76064_2162_1_977 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_2162_1_973 M) M ec76064_2162_1_150 ec76064_2162_1_356 ec76064_2162_1_315 (ec76064_2162_1_1655 M) (ec76064_2162_1_1721 M)) (ec76064_2162_1_241 M)

omit [Fintype I] in
theorem ec76064_2162_1_1901 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) ec76064_2162_1_467 (ec76064_2162_1_1750 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1766 K b R ec76064_2162_1_467 R (ec76064_2162_1_1750 K b R) (ec76064_2162_1_1770 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1911 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1907 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1913 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_2162_1_1907 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1914 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add k l) Bool.false :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_2162_1_1907 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1915 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add k l) Bool.true :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1907 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1916 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1907 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1917 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add k l) Bool.false :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_1907 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1925 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add k l) Bool.false :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_2162_1_1924 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1926 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add k l) Bool.true :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1924 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1928 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add k l) Bool.false :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_1924 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1930 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_2162_1_1924 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1931 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1924 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1932 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1924 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1955 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) d t :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1956 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1957 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1958 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46915672) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46915672) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46915672) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1959 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1960 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add k l) Bool.false :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1961 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1962 :
    ∀ (K b R M x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1963 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add k l) Bool.true :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1964 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add k l) Bool.false :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1965 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1966 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1967 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1968 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add k l) Bool.false :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1969 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1954 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1972 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) ec76064_2162_1_411 (ec76064_2162_1_1688 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1766 K b R ec76064_2162_1_411 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1688 K b R) (ec76064_2162_1_1901 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1984 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) ec76064_2162_1_305 (ec76064_2162_1_1636 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1766 K b R ec76064_2162_1_305 ec76064_2162_1_819 (ec76064_2162_1_1636 K b R) (ec76064_2162_1_1972 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1989 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) ec76064_2162_1_186 (ec76064_2162_1_1417 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1766 K b R ec76064_2162_1_186 (ec76064_2162_1_1164 K b R) (ec76064_2162_1_1417 K b R) (ec76064_2162_1_1984 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1994 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) ec76064_2162_1_134 (ec76064_2162_1_1345 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1766 K b R ec76064_2162_1_134 (ec76064_2162_1_491 R) (ec76064_2162_1_1345 K b R) (ec76064_2162_1_1989 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1995 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R)) (ec76064_2162_1_491 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_512 ec76064_2162_1_134) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1768 K b R ec76064_2162_1_134 (ec76064_2162_1_491 R) (ec76064_2162_1_1345 K b R) (ec76064_2162_1_1989 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1998 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R) ec76064_2162_1_47 ec76064_2162_1_350 :=
  fun (K b R : Real) ↦ ec76064_2162_1_1766 K b R ec76064_2162_1_47 (ec76064_2162_1_1255 K b R) ec76064_2162_1_350 (ec76064_2162_1_1994 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2001 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64) ec76064_2162_1_512 (ec76064_2162_1_1755 K b R)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_512 (nat_lit 1)) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1768 K b R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64)) (ec76064_2162_1_1998 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2003 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_15 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_940) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_940 (ec76064_2162_1_15 K) (ec76064_2162_1_1949 K b R M) (ec76064_2162_1_1957 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2004 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_940 (ec76064_2162_1_1949 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_940 (ec76064_2162_1_15 K) (ec76064_2162_1_1949 K b R M) (ec76064_2162_1_1957 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2019 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_922 (ec76064_2162_1_1946 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_922 (ec76064_2162_1_613 K) (ec76064_2162_1_1946 K b R M) (ec76064_2162_1_2004 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2026 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_903 (ec76064_2162_1_1940 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_903 (ec76064_2162_1_660 K) (ec76064_2162_1_1940 K b R M) (ec76064_2162_1_2019 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2071 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_491 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_868) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_868 (ec76064_2162_1_491 R) (ec76064_2162_1_1936 K b R M) (ec76064_2162_1_2026 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2072 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_868 (ec76064_2162_1_1936 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_868 (ec76064_2162_1_491 R) (ec76064_2162_1_1936 K b R M) (ec76064_2162_1_2026 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2073 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_491 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_868) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_868 (ec76064_2162_1_491 R) (ec76064_2162_1_1936 K b R M) (ec76064_2162_1_2026 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2122 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_827 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_835) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_835 (ec76064_2162_1_827 K) (ec76064_2162_1_1934 K b R M) (ec76064_2162_1_2072 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2123 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_835 (ec76064_2162_1_1934 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_835 (ec76064_2162_1_827 K) (ec76064_2162_1_1934 K b R M) (ec76064_2162_1_2072 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2124 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_827 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_835) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_835 (ec76064_2162_1_827 K) (ec76064_2162_1_1934 K b R M) (ec76064_2162_1_2072 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2177 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_824 (ec76064_2162_1_1899 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_824 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1899 K b R M) (ec76064_2162_1_2123 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2178 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_1276 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_824) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_824 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1899 K b R M) (ec76064_2162_1_2123 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2179 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_1276 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_824) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_824 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1899 K b R M) (ec76064_2162_1_2123 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2211 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add ec76064_2162_1_1265 ec76064_2162_1_1266) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1772 K b R ec76064_2162_1_1265 ec76064_2162_1_1266 Bool.false Bool.false (ec76064_2162_1_1775 K b R ec76064_2162_1_1243 Bool.false (nat_lit 1) (ec76064_2162_1_1773 K b R (ec76064_2162_1_1255 K b R) (ec76064_2162_1_1227 K b R) ec76064_2162_1_586 ec76064_2162_1_1023 (ec76064_2162_1_1767 K b R ec76064_2162_1_47 (ec76064_2162_1_1255 K b R) ec76064_2162_1_350 (ec76064_2162_1_1994 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_2162_1_1769 K b R) (ec76064_2162_1_1029 K b R) (ec76064_2162_1_491 R) ec76064_2162_1_708 ec76064_2162_1_639 (ec76064_2162_1_1768 K b R ec76064_2162_1_411 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1688 K b R) (ec76064_2162_1_1901 K b R)) (ec76064_2162_1_1995 K b R)) (ec76064_2162_1_1218 K b R))) (ec76064_2162_1_1775 K b R ec76064_2162_1_1250 Bool.false (nat_lit 1) (ec76064_2162_1_1776 K b R (ec76064_2162_1_252 R) (ec76064_2162_1_491 R) ec76064_2162_1_979 ec76064_2162_1_639 (ec76064_2162_1_1774 K b R R ec76064_2162_1_150 ec76064_2162_1_742 ec76064_2162_1_576 (ec76064_2162_1_1767 K b R ec76064_2162_1_467 R (ec76064_2162_1_1750 K b R) (ec76064_2162_1_1770 K b R)) (ec76064_2162_1_1767 K b R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64)) (ec76064_2162_1_1998 K b R))) (ec76064_2162_1_1995 K b R) (ec76064_2162_1_222 R)))

omit [Fintype I] in
theorem ec76064_2162_1_2216 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_1255 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_784) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_784 (ec76064_2162_1_1255 K b R) (ec76064_2162_1_1890 K b R M) (ec76064_2162_1_2177 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2217 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_784 (ec76064_2162_1_1890 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_784 (ec76064_2162_1_1255 K b R) (ec76064_2162_1_1890 K b R M) (ec76064_2162_1_2177 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2218 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_1255 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_784) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_784 (ec76064_2162_1_1255 K b R) (ec76064_2162_1_1890 K b R M) (ec76064_2162_1_2177 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2250 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_765 (ec76064_2162_1_1885 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_765 ec76064_2162_1_88 (ec76064_2162_1_1885 K b R M) (ec76064_2162_1_2217 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2251 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_765) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_765 ec76064_2162_1_88 (ec76064_2162_1_1885 K b R M) (ec76064_2162_1_2217 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2252 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) ec76064_2162_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_765) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_765 ec76064_2162_1_88 (ec76064_2162_1_1885 K b R M) (ec76064_2162_1_2217 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2281 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_748 (ec76064_2162_1_1880 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_748 ec76064_2162_1_91 (ec76064_2162_1_1880 K b R M) (ec76064_2162_1_2250 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2282 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) ec76064_2162_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_748) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_748 ec76064_2162_1_91 (ec76064_2162_1_1880 K b R M) (ec76064_2162_1_2250 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2283 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_748) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_748 ec76064_2162_1_91 (ec76064_2162_1_1880 K b R M) (ec76064_2162_1_2250 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2307 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_546 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_706) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_706 (ec76064_2162_1_546 M) (ec76064_2162_1_1860 K b R M) (ec76064_2162_1_2281 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2308 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_706 (ec76064_2162_1_1860 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_706 (ec76064_2162_1_546 M) (ec76064_2162_1_1860 K b R M) (ec76064_2162_1_2281 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2309 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_546 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_706) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_706 (ec76064_2162_1_546 M) (ec76064_2162_1_1860 K b R M) (ec76064_2162_1_2281 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2311 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1769 K b R) (Nat.add ec76064_2162_1_944 ec76064_2162_1_1540) (Bool.or Bool.false Bool.false) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1772 K b R ec76064_2162_1_944 ec76064_2162_1_1540 Bool.false Bool.false (ec76064_2162_1_1773 K b R ec76064_2162_1_848 ec76064_2162_1_150 ec76064_2162_1_718 ec76064_2162_1_556 (ec76064_2162_1_1771 K b R ec76064_2162_1_819 ec76064_2162_1_698 (nat_lit 2) (ec76064_2162_1_1767 K b R ec76064_2162_1_305 ec76064_2162_1_819 (ec76064_2162_1_1636 K b R) (ec76064_2162_1_1972 K b R))) (ec76064_2162_1_2001 K b R) ec76064_2162_1_1411) (ec76064_2162_1_2211 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_2346 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_700 (ec76064_2162_1_1853 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_700 ec76064_2162_1_89 (ec76064_2162_1_1853 K b R M) (ec76064_2162_1_2308 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2347 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_700) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_700 ec76064_2162_1_89 (ec76064_2162_1_1853 K b R M) (ec76064_2162_1_2308 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2348 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) ec76064_2162_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_700) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_700 ec76064_2162_1_89 (ec76064_2162_1_1853 K b R M) (ec76064_2162_1_2308 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2378 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_1437 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_653) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_653 (ec76064_2162_1_1437 K b R) (ec76064_2162_1_1837 K b R M) (ec76064_2162_1_2346 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2379 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_1437 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_653) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_653 (ec76064_2162_1_1437 K b R) (ec76064_2162_1_1837 K b R M) (ec76064_2162_1_2346 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2380 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_653 (ec76064_2162_1_1837 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_653 (ec76064_2162_1_1437 K b R) (ec76064_2162_1_1837 K b R M) (ec76064_2162_1_2346 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2401 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_633 (ec76064_2162_1_1829 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_633 ec76064_2162_1_95 (ec76064_2162_1_1829 K b R M) (ec76064_2162_1_2380 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2402 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_633) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_633 ec76064_2162_1_95 (ec76064_2162_1_1829 K b R M) (ec76064_2162_1_2380 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2403 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) ec76064_2162_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_633) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_633 ec76064_2162_1_95 (ec76064_2162_1_1829 K b R M) (ec76064_2162_1_2380 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2419 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_592 (ec76064_2162_1_1783 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_592 (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1783 K b R M) (ec76064_2162_1_2401 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2420 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_1511 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_592) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_592 (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1783 K b R M) (ec76064_2162_1_2401 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2421 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_1511 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_592) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_592 (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1783 K b R M) (ec76064_2162_1_2401 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2434 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_43 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_570) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_570 (ec76064_2162_1_43 M) (ec76064_2162_1_1763 K b R) (ec76064_2162_1_2419 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2435 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_43 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_570) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_570 (ec76064_2162_1_43 M) (ec76064_2162_1_1763 K b R) (ec76064_2162_1_2419 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2436 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_570 (ec76064_2162_1_1763 K b R) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_570 (ec76064_2162_1_43 M) (ec76064_2162_1_1763 K b R) (ec76064_2162_1_2419 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2443 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) ec76064_2162_1_834 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_532) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_532 ec76064_2162_1_834 (ec76064_2162_1_1729 K b R) (ec76064_2162_1_2436 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2444 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_834) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_532) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_532 ec76064_2162_1_834 (ec76064_2162_1_1729 K b R) (ec76064_2162_1_2436 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2445 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_532 (ec76064_2162_1_1729 K b R) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_532 ec76064_2162_1_834 (ec76064_2162_1_1729 K b R) (ec76064_2162_1_2436 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2446 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_464) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_464 ec76064_2162_1_640 (ec76064_2162_1_1689 K b R) (ec76064_2162_1_2445 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2447 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_464 (ec76064_2162_1_1689 K b R) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_464 ec76064_2162_1_640 (ec76064_2162_1_1689 K b R) (ec76064_2162_1_2445 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2448 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) ec76064_2162_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_464) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_464 ec76064_2162_1_640 (ec76064_2162_1_1689 K b R) (ec76064_2162_1_2445 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2455 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) R (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_409) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_409 R (ec76064_2162_1_1676 K b R) (ec76064_2162_1_2447 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2456 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_409) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_409 R (ec76064_2162_1_1676 K b R) (ec76064_2162_1_2447 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2457 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_409 (ec76064_2162_1_1676 K b R) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_409 R (ec76064_2162_1_1676 K b R) (ec76064_2162_1_2447 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2473 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_284 (ec76064_2162_1_1546 K b R) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_284 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1546 K b R) (ec76064_2162_1_2457 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2474 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_1029 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_284) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_284 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1546 K b R) (ec76064_2162_1_2457 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2475 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_1029 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_284) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_284 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1546 K b R) (ec76064_2162_1_2457 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2483 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_819) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_195) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_195 ec76064_2162_1_819 (ec76064_2162_1_1399 K b R) (ec76064_2162_1_2473 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2484 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) ec76064_2162_1_819 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_195) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_195 ec76064_2162_1_819 (ec76064_2162_1_1399 K b R) (ec76064_2162_1_2473 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2485 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_195 (ec76064_2162_1_1399 K b R) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_195 ec76064_2162_1_819 (ec76064_2162_1_1399 K b R) (ec76064_2162_1_2473 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2499 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (ec76064_2162_1_1164 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_131) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_131 (ec76064_2162_1_1164 K b R) ec76064_2162_1_841 (ec76064_2162_1_2485 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2500 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_1164 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_131) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_131 (ec76064_2162_1_1164 K b R) ec76064_2162_1_841 (ec76064_2162_1_2485 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2501 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_131 ec76064_2162_1_841 :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_131 (ec76064_2162_1_1164 K b R) ec76064_2162_1_841 (ec76064_2162_1_2485 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2506 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_634) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 ec76064_2162_1_62) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M ec76064_2162_1_62 ec76064_2162_1_634 ec76064_2162_1_382 (ec76064_2162_1_2501 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2507 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) ec76064_2162_1_634 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 ec76064_2162_1_62) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M ec76064_2162_1_62 ec76064_2162_1_634 ec76064_2162_1_382 (ec76064_2162_1_2501 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2508 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M) ec76064_2162_1_62 ec76064_2162_1_382 :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1955 K b R M ec76064_2162_1_62 ec76064_2162_1_634 ec76064_2162_1_382 (ec76064_2162_1_2501 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2513 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994 (nat_lit 1)) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1956 K b R M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46915672)) (ec76064_2162_1_2508 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2514 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46915672) ec76064_2162_1_994 (ec76064_2162_1_1952 K b R M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994 (nat_lit 1)) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1958 K b R M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46915672)) (ec76064_2162_1_2508 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2762 :
    ∀ (K b R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1583 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2764 :
    ∀ (K b R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1579 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2765 :
    ∀ (K b R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) (Nat.add k l) (Bool.or s t) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1581 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2766 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_269 d) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1574 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2768 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_294 d) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1745 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2777 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2781 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1701 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2790 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1747 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2791 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1703 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2793 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1697 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2795 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1966 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2802 :
    ∀ (K b R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) (Nat.add k l) (Bool.or s t) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2765 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2803 :
    ∀ (K b R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2762 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2804 :
    ∀ (K b R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2764 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2807 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_269 d) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2766 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2810 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2781 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2813 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2791 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2817 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2790 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2822 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_294 d) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2768 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2828 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1696 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2793 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2833 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2795 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2836 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2777 K b R M

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SimulationPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing simulation primes

The Chebyshev estimate in `OAI.NumberTheory.Transcendence.MumfordTate.D.Collision`
gives enough primes in the prescribed logarithmic interval even after removing
the prime factors of the exceptional integer.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.Probe

open Real Finset Function

@[reducible] noncomputable def ec99356_1262_1_285 :
    Nat :=
  Nat.add ec99356_1262_1_164 ec99356_1262_1_165

end OAI.NumberTheory.EffectiveVojta.Obstruction.Probe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1292_1_79 :
    Nat :=
  ec74239_1292_1_61 ec74239_1292_1_3

@[reducible] noncomputable def ec74239_1292_1_130 :
    Nat :=
  Nat.add ec74239_1292_1_81 ec74239_1292_1_79

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


