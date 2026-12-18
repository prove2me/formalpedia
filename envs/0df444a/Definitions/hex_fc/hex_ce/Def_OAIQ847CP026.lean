-- Prove2me | Definitions.hex_fc.hex_ce.Def_OAIQ847CP026
-- name    : OAIQ847CP026
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:29:08.980078+00:00
-- url     : https://prove2.me/theorems/fcce1176-22b0-560a-93f4-5e1f6115f27e
-- title:
--   Definitions bundle OAIQ847CP026 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1748 declarations of OpenAI's Lean: 1748 definitions. The definitions and types are `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_1`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_100`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_103`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_105`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_107`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_109`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_11`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_113`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_114`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_115`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_117`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_118`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_119`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_12`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_120`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_121`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_123`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_125`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_126`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_127`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_128`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_129`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_13`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_131`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_132`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_133`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_134`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_135`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_137`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_139`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_140`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_141`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_142`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_143`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_144`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_145`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_146`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_147`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_148`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec23643_11235_1_149` and 1708 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`Transcendence_Mobile_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Transfer.lean).
--
--   **Imports.** It imports the bundles `OAIQ847CP021` and `OAIQ847CP022` of this split.
--
--   **Imported by** (directly, in this split): none.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_73.hex_7c.Def_OAIQ847CP021
import Definitions.hex_e3.hex_b8.Def_OAIQ847CP022

section
-- module Solutions.OAIQ847CP.Transcendence_Mobile_Transfer
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

variable {t r : ℝ}

@[reducible] noncomputable def ec23643_5585_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_104

@[reducible] noncomputable def ec23643_5585_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_135

@[reducible] noncomputable def ec23643_5585_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_172

@[reducible] noncomputable def ec23643_5585_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_182

@[reducible] noncomputable def ec23643_5585_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_187

@[reducible] noncomputable def ec23643_5585_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_195

@[reducible] noncomputable def ec23643_5585_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_206

@[reducible] noncomputable def ec23643_5585_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_215

@[reducible] noncomputable def ec23643_5585_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_223

@[reducible] noncomputable def ec23643_5585_1_239 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6071600) ec23643_5585_1_233

@[reducible] noncomputable def ec23643_5585_1_243 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_239

@[reducible] noncomputable def ec23643_5585_1_244 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_239

@[reducible] noncomputable def ec23643_5585_1_247 :
    Nat :=
  ec23643_5585_1_243 (nat_lit 1)

@[reducible] noncomputable def ec23643_5585_1_249 :
    Nat :=
  ec23643_5585_1_244 (nat_lit 1)

@[reducible] noncomputable def ec23643_5585_1_251 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_5585_1_249

@[reducible] noncomputable def ec23643_5585_1_253 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_5585_1_247

@[reducible] noncomputable def ec23643_5585_1_254 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_19

@[reducible] noncomputable def ec23643_5585_1_256 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_5585_1_247

@[reducible] noncomputable def ec23643_5585_1_257 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_19

@[reducible] noncomputable def ec23643_5585_1_262 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_32

@[reducible] noncomputable def ec23643_5585_1_263 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_5585_1_257

@[reducible] noncomputable def ec23643_5585_1_264 :
    Nat :=
  Nat.mul (nat_lit 406) ec23643_5585_1_254

@[reducible] noncomputable def ec23643_5585_1_266 :
    Nat :=
  Nat.mul (nat_lit 1) ec23643_5585_1_254

@[reducible] noncomputable def ec23643_5585_1_267 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_32

@[reducible] noncomputable def ec23643_5585_1_269 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1238909)) ec23643_5585_1_253

@[reducible] noncomputable def ec23643_5585_1_274 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_67

@[reducible] noncomputable def ec23643_5585_1_277 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_67

@[reducible] noncomputable def ec23643_5585_1_278 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_104

@[reducible] noncomputable def ec23643_5585_1_281 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_104

@[reducible] noncomputable def ec23643_5585_1_285 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_135

@[reducible] noncomputable def ec23643_5585_1_287 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_135

@[reducible] noncomputable def ec23643_5585_1_291 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_172

@[reducible] noncomputable def ec23643_5585_1_294 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_5585_1_287

@[reducible] noncomputable def ec23643_5585_1_295 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_172

@[reducible] noncomputable def ec23643_5585_1_301 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_182

@[reducible] noncomputable def ec23643_5585_1_303 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_182

@[reducible] noncomputable def ec23643_5585_1_306 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_187

@[reducible] noncomputable def ec23643_5585_1_308 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_187

@[reducible] noncomputable def ec23643_5585_1_315 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_195

@[reducible] noncomputable def ec23643_5585_1_316 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_195

@[reducible] noncomputable def ec23643_5585_1_320 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_206

@[reducible] noncomputable def ec23643_5585_1_321 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_206

@[reducible] noncomputable def ec23643_5585_1_324 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_215

@[reducible] noncomputable def ec23643_5585_1_325 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_215

@[reducible] noncomputable def ec23643_5585_1_326 :
    Nat :=
  Nat.mul (nat_lit 1) ec23643_5585_1_324

@[reducible] noncomputable def ec23643_5585_1_327 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_223

@[reducible] noncomputable def ec23643_5585_1_328 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_223

@[reducible] noncomputable def ec23643_5585_1_333 :
    Nat :=
  ec23643_5585_1_243 ec23643_5585_1_233

@[reducible] noncomputable def ec23643_5585_1_335 :
    Nat :=
  ec23643_5585_1_244 ec23643_5585_1_233

@[reducible] noncomputable def ec23643_5585_1_339 :
    Nat :=
  Nat.mul (nat_lit 256) ec23643_5585_1_335

@[reducible] noncomputable def ec23643_5585_1_359 :
    Nat :=
  Nat.add ec23643_5585_1_263 ec23643_5585_1_256

@[reducible] noncomputable def ec23643_5585_1_361 :
    Nat :=
  Nat.add ec23643_5585_1_251 ec23643_5585_1_277

@[reducible] noncomputable def ec23643_5585_1_362 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 586)) ec23643_5585_1_359

@[reducible] noncomputable def ec23643_5585_1_364 :
    Nat :=
  Nat.add ec23643_5585_1_274 ec23643_5585_1_262

@[reducible] noncomputable def ec23643_5585_1_365 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_361

@[reducible] noncomputable def ec23643_5585_1_367 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_364

@[reducible] noncomputable def ec23643_5585_1_368 :
    Nat :=
  Nat.add ec23643_5585_1_267 ec23643_5585_1_285

@[reducible] noncomputable def ec23643_5585_1_370 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_368

@[reducible] noncomputable def ec23643_5585_1_373 :
    Nat :=
  Nat.add ec23643_5585_1_294 ec23643_5585_1_278

@[reducible] noncomputable def ec23643_5585_1_374 :
    Nat :=
  Nat.add ec23643_5585_1_281 ec23643_5585_1_301

@[reducible] noncomputable def ec23643_5585_1_375 :
    Nat :=
  Nat.add ec23643_5585_1_315 ec23643_5585_1_266

@[reducible] noncomputable def ec23643_5585_1_376 :
    Nat :=
  Nat.add ec23643_5585_1_291 ec23643_5585_1_285

@[reducible] noncomputable def ec23643_5585_1_377 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_373

@[reducible] noncomputable def ec23643_5585_1_384 :
    Nat :=
  Nat.add ec23643_5585_1_325 ec23643_5585_1_254

@[reducible] noncomputable def ec23643_5585_1_385 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_374

@[reducible] noncomputable def ec23643_5585_1_386 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_376

@[reducible] noncomputable def ec23643_5585_1_388 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25599)) ec23643_5585_1_384

@[reducible] noncomputable def ec23643_5585_1_391 :
    Nat :=
  Nat.add ec23643_5585_1_339 ec23643_5585_1_264

@[reducible] noncomputable def ec23643_5585_1_392 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec23643_5585_1_391

@[reducible] noncomputable def ec23643_5585_1_402 :
    Nat :=
  Nat.add ec23643_5585_1_295 ec23643_5585_1_327

@[reducible] noncomputable def ec23643_5585_1_403 :
    Nat :=
  Nat.add ec23643_5585_1_316 ec23643_5585_1_321

@[reducible] noncomputable def ec23643_5585_1_404 :
    Nat :=
  Nat.add ec23643_5585_1_308 ec23643_5585_1_324

@[reducible] noncomputable def ec23643_5585_1_410 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_403

@[reducible] noncomputable def ec23643_5585_1_415 :
    Nat :=
  Nat.add ec23643_5585_1_269 ec23643_5585_1_362

@[reducible] noncomputable def ec23643_5585_1_417 :
    Nat :=
  Nat.add ec23643_5585_1_326 ec23643_5585_1_333

@[reducible] noncomputable def ec23643_5585_1_428 :
    Nat :=
  Nat.add ec23643_5585_1_306 ec23643_5585_1_375

@[reducible] noncomputable def ec23643_5585_1_430 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_428

@[reducible] noncomputable def ec23643_5585_1_432 :
    Nat :=
  Nat.add ec23643_5585_1_303 ec23643_5585_1_404

@[reducible] noncomputable def ec23643_5585_1_433 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_432

@[reducible] noncomputable def ec23643_5585_1_438 :
    Nat :=
  Nat.add ec23643_5585_1_320 ec23643_5585_1_402

@[reducible] noncomputable def ec23643_5585_1_445 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_438

@[reducible] noncomputable def ec23643_5585_1_447 :
    Nat :=
  Nat.add ec23643_5585_1_367 ec23643_5585_1_377

@[reducible] noncomputable def ec23643_5585_1_449 :
    Nat :=
  Nat.add ec23643_5585_1_328 ec23643_5585_1_417

@[reducible] noncomputable def ec23643_5585_1_451 :
    Nat :=
  ec23643_5585_1_14 ec23643_5585_1_449

@[reducible] noncomputable def ec23643_5585_1_453 :
    Nat :=
  Nat.add ec23643_5585_1_365 ec23643_5585_1_410

@[reducible] noncomputable def ec23643_5585_1_454 :
    Nat :=
  Nat.add ec23643_5585_1_392 ec23643_5585_1_370

@[reducible] noncomputable def ec23643_5585_1_456 :
    Nat :=
  Nat.add ec23643_5585_1_386 ec23643_5585_1_415

@[reducible] noncomputable def ec23643_5585_1_457 :
    Nat :=
  Nat.add ec23643_5585_1_433 ec23643_5585_1_385

@[reducible] noncomputable def ec23643_5585_1_460 :
    Nat :=
  Nat.add ec23643_5585_1_388 ec23643_5585_1_451

@[reducible] noncomputable def ec23643_5585_1_465 :
    Nat :=
  Nat.add ec23643_5585_1_445 ec23643_5585_1_430

@[reducible] noncomputable def ec23643_5585_1_470 :
    Nat :=
  Nat.add ec23643_5585_1_447 ec23643_5585_1_453

@[reducible] noncomputable def ec23643_5585_1_478 :
    Nat :=
  Nat.add ec23643_5585_1_460 ec23643_5585_1_454

@[reducible] noncomputable def ec23643_5585_1_486 :
    Nat :=
  Nat.add ec23643_5585_1_457 ec23643_5585_1_465

@[reducible] noncomputable def ec23643_5585_1_498 :
    Nat :=
  Nat.add ec23643_5585_1_456 ec23643_5585_1_470

@[reducible] noncomputable def ec23643_5585_1_504 :
    Nat :=
  Nat.add ec23643_5585_1_478 ec23643_5585_1_486

@[reducible] noncomputable def ec23643_5955_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec23643_5955_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) ec23643_5955_1_1

@[reducible] noncomputable def ec23643_5955_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec23643_5955_1_0

@[reducible] noncomputable def ec23643_5955_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) ec23643_5955_1_14

@[reducible] noncomputable def ec23643_5955_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec23643_5955_1_15

@[reducible] noncomputable def ec23643_5955_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) ec23643_5955_1_19

@[reducible] noncomputable def ec23643_5955_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec23643_5955_1_21

@[reducible] noncomputable def ec23643_5955_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec23643_5955_1_27

@[reducible] noncomputable def ec23643_5955_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) ec23643_5955_1_26

@[reducible] noncomputable def ec23643_5955_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec23643_5955_1_28

@[reducible] noncomputable def ec23643_5955_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) ec23643_5955_1_29

@[reducible] noncomputable def ec23643_5955_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5955_1_35

@[reducible] noncomputable def ec23643_5955_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5955_1_35

@[reducible] noncomputable def ec23643_5955_1_38 :
    Nat :=
  ec23643_5955_1_37 (nat_lit 1)

@[reducible] noncomputable def ec23643_5955_1_39 :
    Nat :=
  ec23643_5955_1_36 (nat_lit 1)

@[reducible] noncomputable def ec23643_5955_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec23643_5955_1_32

@[reducible] noncomputable def ec23643_5955_1_44 :
    Nat :=
  ec23643_5955_1_36 ec23643_5955_1_1

@[reducible] noncomputable def ec23643_5955_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec23643_5955_1_40

@[reducible] noncomputable def ec23643_5955_1_46 :
    Nat :=
  ec23643_5955_1_37 ec23643_5955_1_1

@[reducible] noncomputable def ec23643_5955_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec23643_5955_1_45

@[reducible] noncomputable def ec23643_5955_1_51 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_5955_1_46

@[reducible] noncomputable def ec23643_5955_1_52 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_5955_1_44

@[reducible] noncomputable def ec23643_5955_1_53 :
    Nat :=
  ec23643_5955_1_36 ec23643_5955_1_14

@[reducible] noncomputable def ec23643_5955_1_54 :
    Nat :=
  ec23643_5955_1_37 ec23643_5955_1_14

@[reducible] noncomputable def ec23643_5955_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5955_1_50

@[reducible] noncomputable def ec23643_5955_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5955_1_50

@[reducible] noncomputable def ec23643_5955_1_60 :
    Nat :=
  ec23643_5955_1_37 ec23643_5955_1_19

@[reducible] noncomputable def ec23643_5955_1_61 :
    Nat :=
  ec23643_5955_1_36 ec23643_5955_1_19

@[reducible] noncomputable def ec23643_5955_1_62 :
    Nat :=
  ec23643_5955_1_56 (nat_lit 1)

@[reducible] noncomputable def ec23643_5955_1_64 :
    Nat :=
  ec23643_5955_1_57 (nat_lit 1)

@[reducible] noncomputable def ec23643_5955_1_66 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99699)) ec23643_5955_1_51

@[reducible] noncomputable def ec23643_5955_1_67 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_5955_1_60

@[reducible] noncomputable def ec23643_5955_1_68 :
    Nat :=
  ec23643_5955_1_37 ec23643_5955_1_26

@[reducible] noncomputable def ec23643_5955_1_70 :
    Nat :=
  ec23643_5955_1_36 ec23643_5955_1_26

@[reducible] noncomputable def ec23643_5955_1_72 :
    Nat :=
  ec23643_5955_1_56 ec23643_5955_1_0

@[reducible] noncomputable def ec23643_5955_1_73 :
    Nat :=
  Nat.mul (nat_lit 1000) ec23643_5955_1_61

@[reducible] noncomputable def ec23643_5955_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 410784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 410784) (nat_lit 1) ec23643_5955_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 410784))

@[reducible] noncomputable def ec23643_5955_1_79 :
    Nat :=
  ec23643_5955_1_37 ec23643_5955_1_29

@[reducible] noncomputable def ec23643_5955_1_80 :
    Nat :=
  ec23643_5955_1_56 ec23643_5955_1_15

@[reducible] noncomputable def ec23643_5955_1_82 :
    Nat :=
  ec23643_5955_1_36 ec23643_5955_1_29

@[reducible] noncomputable def ec23643_5955_1_84 :
    Nat :=
  ec23643_5955_1_57 ec23643_5955_1_15

@[reducible] noncomputable def ec23643_5955_1_87 :
    Nat :=
  ec23643_5955_1_56 ec23643_5955_1_21

@[reducible] noncomputable def ec23643_5955_1_88 :
    Nat :=
  ec23643_5955_1_57 ec23643_5955_1_21

@[reducible] noncomputable def ec23643_5955_1_89 :
    Nat :=
  ec23643_5955_1_56 ec23643_5955_1_27

@[reducible] noncomputable def ec23643_5955_1_90 :
    Nat :=
  ec23643_5955_1_57 ec23643_5955_1_27

@[reducible] noncomputable def ec23643_5955_1_91 :
    Nat :=
  ec23643_5955_1_56 ec23643_5955_1_28

@[reducible] noncomputable def ec23643_5955_1_93 :
    Nat :=
  ec23643_5955_1_57 ec23643_5955_1_28

@[reducible] noncomputable def ec23643_5955_1_94 :
    Nat :=
  ec23643_5955_1_57 ec23643_5955_1_32

@[reducible] noncomputable def ec23643_5955_1_95 :
    Nat :=
  ec23643_5955_1_56 ec23643_5955_1_32

@[reducible] noncomputable def ec23643_5955_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 410784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 410784) ec23643_5955_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 410784) ec23643_5955_1_1 ec23643_5955_1_18 ec23643_5955_1_74

@[reducible] noncomputable def ec23643_5955_1_97 :
    Nat :=
  ec23643_5955_1_57 ec23643_5955_1_40

@[reducible] noncomputable def ec23643_5955_1_98 :
    Nat :=
  Nat.add ec23643_5955_1_52 ec23643_5955_1_38

@[reducible] noncomputable def ec23643_5955_1_99 :
    Nat :=
  ec23643_5955_1_56 ec23643_5955_1_40

@[reducible] noncomputable def ec23643_5955_1_100 :
    Nat :=
  ec23643_5955_1_57 ec23643_5955_1_45

@[reducible] noncomputable def ec23643_5955_1_101 :
    Nat :=
  ec23643_5955_1_5 ec23643_5955_1_98

@[reducible] noncomputable def ec23643_5955_1_102 :
    Nat :=
  Nat.add ec23643_5955_1_39 ec23643_5955_1_79

@[reducible] noncomputable def ec23643_5955_1_103 :
    Nat :=
  Nat.add ec23643_5955_1_70 ec23643_5955_1_54

@[reducible] noncomputable def ec23643_5955_1_104 :
    Nat :=
  Nat.add ec23643_5955_1_53 ec23643_5955_1_67

@[reducible] noncomputable def ec23643_5955_1_105 :
    Nat :=
  ec23643_5955_1_5 ec23643_5955_1_102

@[reducible] noncomputable def ec23643_5955_1_106 :
    Nat :=
  Nat.add ec23643_5955_1_72 ec23643_5955_1_64

@[reducible] noncomputable def ec23643_5955_1_107 :
    Nat :=
  Nat.add ec23643_5955_1_73 ec23643_5955_1_68

@[reducible] noncomputable def ec23643_5955_1_108 :
    Nat :=
  Nat.add ec23643_5955_1_82 ec23643_5955_1_60

@[reducible] noncomputable def ec23643_5955_1_109 :
    Nat :=
  Nat.add ec23643_5955_1_62 ec23643_5955_1_88

@[reducible] noncomputable def ec23643_5955_1_110 :
    Nat :=
  ec23643_5955_1_5 ec23643_5955_1_108

@[reducible] noncomputable def ec23643_5955_1_111 :
    Nat :=
  Nat.add ec23643_5955_1_87 ec23643_5955_1_89

@[reducible] noncomputable def ec23643_5955_1_112 :
    Nat :=
  Nat.add ec23643_5955_1_80 ec23643_5955_1_93

@[reducible] noncomputable def ec23643_5955_1_114 :
    Nat :=
  Nat.add ec23643_5955_1_90 ec23643_5955_1_94

@[reducible] noncomputable def ec23643_5955_1_116 :
    Nat :=
  Nat.add ec23643_5955_1_66 ec23643_5955_1_105

@[reducible] noncomputable def ec23643_5955_1_117 :
    Nat :=
  Nat.add ec23643_5955_1_95 ec23643_5955_1_97

@[reducible] noncomputable def ec23643_5955_1_118 :
    Nat :=
  Nat.add ec23643_5955_1_99 ec23643_5955_1_100

@[reducible] noncomputable def ec23643_5955_1_119 :
    Nat :=
  Nat.add ec23643_5955_1_104 ec23643_5955_1_101

@[reducible] noncomputable def ec23643_5955_1_120 :
    Nat :=
  Nat.add ec23643_5955_1_111 ec23643_5955_1_84

@[reducible] noncomputable def ec23643_5955_1_124 :
    Nat :=
  Nat.add ec23643_5955_1_107 ec23643_5955_1_103

@[reducible] noncomputable def ec23643_5955_1_125 :
    Nat :=
  Nat.add ec23643_5955_1_106 ec23643_5955_1_109

@[reducible] noncomputable def ec23643_5955_1_126 :
    Nat :=
  Nat.add ec23643_5955_1_91 ec23643_5955_1_114

@[reducible] noncomputable def ec23643_5955_1_129 :
    Nat :=
  Nat.add ec23643_5955_1_110 ec23643_5955_1_116

@[reducible] noncomputable def ec23643_5955_1_131 :
    Nat :=
  Nat.add ec23643_5955_1_120 ec23643_5955_1_112

@[reducible] noncomputable def ec23643_5955_1_135 :
    Nat :=
  Nat.add ec23643_5955_1_126 ec23643_5955_1_117

@[reducible] noncomputable def ec23643_5955_1_136 :
    Nat :=
  Nat.add ec23643_5955_1_118 ec23643_5955_1_125

@[reducible] noncomputable def ec23643_5955_1_147 :
    Nat :=
  Nat.add ec23643_5955_1_119 ec23643_5955_1_124

@[reducible] noncomputable def ec23643_5955_1_159 :
    Nat :=
  Nat.add ec23643_5955_1_131 ec23643_5955_1_135

@[reducible] noncomputable def ec23643_6442_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) (nat_lit 1)

@[reducible] noncomputable def ec23643_6442_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_3

@[reducible] noncomputable def ec23643_6442_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_9

@[reducible] noncomputable def ec23643_6442_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_16

@[reducible] noncomputable def ec23643_6442_1_22 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 54002188332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 54002188332) (nat_lit 1) ec23643_6442_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 54002188332))

@[reducible] noncomputable def ec23643_6442_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_20

@[reducible] noncomputable def ec23643_6442_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_23

@[reducible] noncomputable def ec23643_6442_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_25

@[reducible] noncomputable def ec23643_6442_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_26

@[reducible] noncomputable def ec23643_6442_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_30

@[reducible] noncomputable def ec23643_6442_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_32

@[reducible] noncomputable def ec23643_6442_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_36

@[reducible] noncomputable def ec23643_6442_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 54002188332) ec23643_6442_1_40

@[reducible] noncomputable def ec23643_6442_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6442_1_46

@[reducible] noncomputable def ec23643_6442_1_49 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6442_1_46

@[reducible] noncomputable def ec23643_6442_1_50 :
    Nat :=
  ec23643_6442_1_48 (nat_lit 1)

@[reducible] noncomputable def ec23643_6442_1_51 :
    Nat :=
  ec23643_6442_1_49 (nat_lit 1)

@[reducible] noncomputable def ec23643_6442_1_53 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec23643_6442_1_51

@[reducible] noncomputable def ec23643_6442_1_54 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_6442_1_51

@[reducible] noncomputable def ec23643_6442_1_55 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_3

@[reducible] noncomputable def ec23643_6442_1_56 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_3

@[reducible] noncomputable def ec23643_6442_1_57 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_6442_1_50

@[reducible] noncomputable def ec23643_6442_1_58 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_9

@[reducible] noncomputable def ec23643_6442_1_59 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_9

@[reducible] noncomputable def ec23643_6442_1_60 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13105102847)) ec23643_6442_1_54

@[reducible] noncomputable def ec23643_6442_1_61 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_16

@[reducible] noncomputable def ec23643_6442_1_63 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_16

@[reducible] noncomputable def ec23643_6442_1_64 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_20

@[reducible] noncomputable def ec23643_6442_1_66 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_20

@[reducible] noncomputable def ec23643_6442_1_67 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_23

@[reducible] noncomputable def ec23643_6442_1_68 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_23

@[reducible] noncomputable def ec23643_6442_1_69 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_25

@[reducible] noncomputable def ec23643_6442_1_70 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_25

@[reducible] noncomputable def ec23643_6442_1_71 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_6442_1_68

@[reducible] noncomputable def ec23643_6442_1_72 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_26

@[reducible] noncomputable def ec23643_6442_1_73 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_26

@[reducible] noncomputable def ec23643_6442_1_74 :
    Nat :=
  Nat.mul (nat_lit 65536) ec23643_6442_1_69

@[reducible] noncomputable def ec23643_6442_1_75 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_30

@[reducible] noncomputable def ec23643_6442_1_76 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_30

@[reducible] noncomputable def ec23643_6442_1_77 :
    Nat :=
  Nat.mul (nat_lit 1000) ec23643_6442_1_73

@[reducible] noncomputable def ec23643_6442_1_78 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_32

@[reducible] noncomputable def ec23643_6442_1_79 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_32

@[reducible] noncomputable def ec23643_6442_1_80 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_36

@[reducible] noncomputable def ec23643_6442_1_81 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_36

@[reducible] noncomputable def ec23643_6442_1_82 :
    Nat :=
  ec23643_6442_1_49 ec23643_6442_1_40

@[reducible] noncomputable def ec23643_6442_1_83 :
    Nat :=
  ec23643_6442_1_48 ec23643_6442_1_40

@[reducible] noncomputable def ec23643_6442_1_86 :
    Nat :=
  Nat.add ec23643_6442_1_56 ec23643_6442_1_66

@[reducible] noncomputable def ec23643_6442_1_87 :
    Nat :=
  Nat.add ec23643_6442_1_58 ec23643_6442_1_63

@[reducible] noncomputable def ec23643_6442_1_88 :
    Nat :=
  Nat.add ec23643_6442_1_71 ec23643_6442_1_59

@[reducible] noncomputable def ec23643_6442_1_89 :
    Nat :=
  Nat.add ec23643_6442_1_67 ec23643_6442_1_61

@[reducible] noncomputable def ec23643_6442_1_90 :
    Nat :=
  Nat.add ec23643_6442_1_57 ec23643_6442_1_78

@[reducible] noncomputable def ec23643_6442_1_91 :
    Nat :=
  ec23643_6442_1_0 ec23643_6442_1_90

@[reducible] noncomputable def ec23643_6442_1_92 :
    Nat :=
  Nat.add ec23643_6442_1_82 ec23643_6442_1_53

@[reducible] noncomputable def ec23643_6442_1_93 :
    Nat :=
  Nat.add ec23643_6442_1_77 ec23643_6442_1_70

@[reducible] noncomputable def ec23643_6442_1_95 :
    Nat :=
  Nat.add ec23643_6442_1_81 ec23643_6442_1_67

@[reducible] noncomputable def ec23643_6442_1_96 :
    Nat :=
  Nat.add ec23643_6442_1_75 ec23643_6442_1_72

@[reducible] noncomputable def ec23643_6442_1_97 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131071)) ec23643_6442_1_93

@[reducible] noncomputable def ec23643_6442_1_98 :
    Nat :=
  ec23643_6442_1_2 ec23643_6442_1_95

@[reducible] noncomputable def ec23643_6442_1_99 :
    Nat :=
  ec23643_6442_1_0 ec23643_6442_1_96

@[reducible] noncomputable def ec23643_6442_1_100 :
    Nat :=
  Nat.add ec23643_6442_1_79 ec23643_6442_1_76

@[reducible] noncomputable def ec23643_6442_1_101 :
    Nat :=
  ec23643_6442_1_0 ec23643_6442_1_100

@[reducible] noncomputable def ec23643_6442_1_102 :
    Nat :=
  Nat.add ec23643_6442_1_87 ec23643_6442_1_55

@[reducible] noncomputable def ec23643_6442_1_103 :
    Nat :=
  Nat.add ec23643_6442_1_83 ec23643_6442_1_80

@[reducible] noncomputable def ec23643_6442_1_105 :
    Nat :=
  ec23643_6442_1_2 ec23643_6442_1_103

@[reducible] noncomputable def ec23643_6442_1_106 :
    Nat :=
  Nat.add ec23643_6442_1_64 ec23643_6442_1_89

@[reducible] noncomputable def ec23643_6442_1_107 :
    Nat :=
  Nat.add ec23643_6442_1_74 ec23643_6442_1_92

@[reducible] noncomputable def ec23643_6442_1_109 :
    Nat :=
  ec23643_6442_1_2 ec23643_6442_1_107

@[reducible] noncomputable def ec23643_6442_1_110 :
    Nat :=
  Nat.add ec23643_6442_1_60 ec23643_6442_1_101

@[reducible] noncomputable def ec23643_6442_1_113 :
    Nat :=
  Nat.add ec23643_6442_1_91 ec23643_6442_1_97

@[reducible] noncomputable def ec23643_6442_1_114 :
    Nat :=
  Nat.add ec23643_6442_1_99 ec23643_6442_1_98

@[reducible] noncomputable def ec23643_6442_1_116 :
    Nat :=
  Nat.add ec23643_6442_1_86 ec23643_6442_1_110

@[reducible] noncomputable def ec23643_6442_1_117 :
    Nat :=
  Nat.add ec23643_6442_1_106 ec23643_6442_1_102

@[reducible] noncomputable def ec23643_6442_1_119 :
    Nat :=
  Nat.add ec23643_6442_1_88 ec23643_6442_1_114

@[reducible] noncomputable def ec23643_6442_1_121 :
    Nat :=
  Nat.add ec23643_6442_1_105 ec23643_6442_1_113

@[reducible] noncomputable def ec23643_6442_1_123 :
    Nat :=
  Nat.add ec23643_6442_1_109 ec23643_6442_1_117

@[reducible] noncomputable def ec23643_6442_1_138 :
    Nat :=
  Nat.add ec23643_6442_1_116 ec23643_6442_1_121

@[reducible] noncomputable def ec23643_6442_1_139 :
    Nat :=
  Nat.add ec23643_6442_1_119 ec23643_6442_1_123

@[reducible] noncomputable def ec23643_6659_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec23643_6659_1_9

@[reducible] noncomputable def ec23643_6659_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec23643_6659_1_11

@[reducible] noncomputable def ec23643_6659_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_1

@[reducible] noncomputable def ec23643_6659_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec23643_6659_1_0

@[reducible] noncomputable def ec23643_6659_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_6659_1_4

@[reducible] noncomputable def ec23643_6659_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_6659_1_8

@[reducible] noncomputable def ec23643_6659_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_14

@[reducible] noncomputable def ec23643_6659_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_14

@[reducible] noncomputable def ec23643_6659_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_18

@[reducible] noncomputable def ec23643_6659_1_28 :
    Nat :=
  ec23643_6659_1_24 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_6659_1_20

@[reducible] noncomputable def ec23643_6659_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec23643_6659_1_13

@[reducible] noncomputable def ec23643_6659_1_31 :
    Nat :=
  ec23643_6659_1_26 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_6659_1_21

@[reducible] noncomputable def ec23643_6659_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec23643_6659_1_19

@[reducible] noncomputable def ec23643_6659_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_34

@[reducible] noncomputable def ec23643_6659_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_34

@[reducible] noncomputable def ec23643_6659_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec23643_6659_1_30

@[reducible] noncomputable def ec23643_6659_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_6659_1_33

@[reducible] noncomputable def ec23643_6659_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_6659_1_29

@[reducible] noncomputable def ec23643_6659_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_27

@[reducible] noncomputable def ec23643_6659_1_50 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_6659_1_28

@[reducible] noncomputable def ec23643_6659_1_51 :
    Nat :=
  ec23643_6659_1_26 ec23643_6659_1_11

@[reducible] noncomputable def ec23643_6659_1_52 :
    Nat :=
  ec23643_6659_1_35 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_53 :
    Nat :=
  ec23643_6659_1_24 ec23643_6659_1_11

@[reducible] noncomputable def ec23643_6659_1_54 :
    Nat :=
  ec23643_6659_1_41 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_48

@[reducible] noncomputable def ec23643_6659_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_48

@[reducible] noncomputable def ec23643_6659_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640))

@[reducible] noncomputable def ec23643_6659_1_61 :
    Nat :=
  ec23643_6659_1_58 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 362676270144862855760445360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 362676270144862855760445360) (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 362676270144862855760445360))

@[reducible] noncomputable def ec23643_6659_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec23643_6659_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec23643_6659_1_46

@[reducible] noncomputable def ec23643_6659_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_6659_1_47

@[reducible] noncomputable def ec23643_6659_1_66 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec23643_6659_1_67 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_6659_1_51

@[reducible] noncomputable def ec23643_6659_1_68 :
    Nat :=
  ec23643_6659_1_41 ec23643_6659_1_0

@[reducible] noncomputable def ec23643_6659_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_49

@[reducible] noncomputable def ec23643_6659_1_70 :
    Nat :=
  ec23643_6659_1_57 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_71 :
    Nat :=
  ec23643_6659_1_35 ec23643_6659_1_0

@[reducible] noncomputable def ec23643_6659_1_72 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_6659_1_54

@[reducible] noncomputable def ec23643_6659_1_73 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) (nat_lit 1) ec23643_6659_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 145600))

@[reducible] noncomputable def ec23643_6659_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_64

@[reducible] noncomputable def ec23643_6659_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_64

@[reducible] noncomputable def ec23643_6659_1_77 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_6659_1_68

@[reducible] noncomputable def ec23643_6659_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_6659_1_65

@[reducible] noncomputable def ec23643_6659_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_69

@[reducible] noncomputable def ec23643_6659_1_80 :
    Nat :=
  Nat.mul (nat_lit 300) ec23643_6659_1_61

@[reducible] noncomputable def ec23643_6659_1_81 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_6659_1_70

@[reducible] noncomputable def ec23643_6659_1_82 :
    Nat :=
  ec23643_6659_1_58 ec23643_6659_1_4

@[reducible] noncomputable def ec23643_6659_1_83 :
    Nat :=
  ec23643_6659_1_57 ec23643_6659_1_4

@[reducible] noncomputable def ec23643_6659_1_84 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_6659_1_70

@[reducible] noncomputable def ec23643_6659_1_85 :
    Nat :=
  ec23643_6659_1_75 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_86 :
    Nat :=
  ec23643_6659_1_35 ec23643_6659_1_19

@[reducible] noncomputable def ec23643_6659_1_87 :
    Nat :=
  ec23643_6659_1_76 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_89 :
    Nat :=
  ec23643_6659_1_76 ec23643_6659_1_9

@[reducible] noncomputable def ec23643_6659_1_90 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_6659_1_85

@[reducible] noncomputable def ec23643_6659_1_91 :
    Nat :=
  ec23643_6659_1_57 ec23643_6659_1_20

@[reducible] noncomputable def ec23643_6659_1_92 :
    Nat :=
  ec23643_6659_1_58 ec23643_6659_1_20

@[reducible] noncomputable def ec23643_6659_1_93 :
    Nat :=
  ec23643_6659_1_75 ec23643_6659_1_9

@[reducible] noncomputable def ec23643_6659_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_79

@[reducible] noncomputable def ec23643_6659_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_6659_1_78

@[reducible] noncomputable def ec23643_6659_1_96 :
    Nat :=
  Nat.add ec23643_6659_1_82 (nat_lit 0)

@[reducible] noncomputable def ec23643_6659_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_95

@[reducible] noncomputable def ec23643_6659_1_98 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2551)) ec23643_6659_1_84

@[reducible] noncomputable def ec23643_6659_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_95

@[reducible] noncomputable def ec23643_6659_1_103 :
    Nat :=
  ec23643_6659_1_99 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_104 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_6659_1_92

@[reducible] noncomputable def ec23643_6659_1_105 :
    Nat :=
  ec23643_6659_1_97 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_106 :
    Nat :=
  ec23643_6659_1_57 ec23643_6659_1_29

@[reducible] noncomputable def ec23643_6659_1_107 :
    Nat :=
  Nat.mul (nat_lit 4) ec23643_6659_1_89

@[reducible] noncomputable def ec23643_6659_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_94

@[reducible] noncomputable def ec23643_6659_1_109 :
    Nat :=
  ec23643_6659_1_75 ec23643_6659_1_13

@[reducible] noncomputable def ec23643_6659_1_110 :
    Nat :=
  Nat.mul (nat_lit 64) ec23643_6659_1_91

@[reducible] noncomputable def ec23643_6659_1_111 :
    Nat :=
  ec23643_6659_1_76 ec23643_6659_1_13

@[reducible] noncomputable def ec23643_6659_1_114 :
    Nat :=
  ec23643_6659_1_10 ec23643_6659_1_96

@[reducible] noncomputable def ec23643_6659_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_108

@[reducible] noncomputable def ec23643_6659_1_117 :
    Nat :=
  ec23643_6659_1_97 ec23643_6659_1_8

@[reducible] noncomputable def ec23643_6659_1_118 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_6659_1_105

@[reducible] noncomputable def ec23643_6659_1_119 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_6659_1_103

@[reducible] noncomputable def ec23643_6659_1_121 :
    Nat :=
  ec23643_6659_1_76 ec23643_6659_1_30

@[reducible] noncomputable def ec23643_6659_1_122 :
    Nat :=
  ec23643_6659_1_75 ec23643_6659_1_30

@[reducible] noncomputable def ec23643_6659_1_123 :
    Nat :=
  ec23643_6659_1_99 ec23643_6659_1_8

@[reducible] noncomputable def ec23643_6659_1_126 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_6659_1_103

@[reducible] noncomputable def ec23643_6659_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_116

@[reducible] noncomputable def ec23643_6659_1_132 :
    Nat :=
  ec23643_6659_1_97 ec23643_6659_1_21

@[reducible] noncomputable def ec23643_6659_1_133 :
    Nat :=
  ec23643_6659_1_76 ec23643_6659_1_46

@[reducible] noncomputable def ec23643_6659_1_135 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_6659_1_122

@[reducible] noncomputable def ec23643_6659_1_136 :
    Nat :=
  ec23643_6659_1_99 ec23643_6659_1_21

@[reducible] noncomputable def ec23643_6659_1_137 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_6659_1_117

@[reducible] noncomputable def ec23643_6659_1_138 :
    Nat :=
  ec23643_6659_1_75 ec23643_6659_1_46

@[reducible] noncomputable def ec23643_6659_1_139 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_6659_1_123

@[reducible] noncomputable def ec23643_6659_1_140 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 34929)) ec23643_6659_1_126

@[reducible] noncomputable def ec23643_6659_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_131

@[reducible] noncomputable def ec23643_6659_1_147 :
    Nat :=
  Nat.add ec23643_6659_1_72 ec23643_6659_1_71

@[reducible] noncomputable def ec23643_6659_1_148 :
    Nat :=
  ec23643_6659_1_99 ec23643_6659_1_33

@[reducible] noncomputable def ec23643_6659_1_152 :
    Nat :=
  ec23643_6659_1_97 ec23643_6659_1_33

@[reducible] noncomputable def ec23643_6659_1_154 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_6659_1_132

@[reducible] noncomputable def ec23643_6659_1_156 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_6659_1_136

@[reducible] noncomputable def ec23643_6659_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_6659_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec23643_6659_1_4 ec23643_6659_1_42 ec23643_6659_1_60

@[reducible] noncomputable def ec23643_6659_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_146

@[reducible] noncomputable def ec23643_6659_1_167 :
    Nat :=
  ec23643_6659_1_97 ec23643_6659_1_47

@[reducible] noncomputable def ec23643_6659_1_168 :
    Nat :=
  ec23643_6659_1_99 ec23643_6659_1_47

@[reducible] noncomputable def ec23643_6659_1_171 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec23643_6659_1_147

@[reducible] noncomputable def ec23643_6659_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_165

@[reducible] noncomputable def ec23643_6659_1_173 :
    Nat :=
  ec23643_6659_1_99 ec23643_6659_1_65

@[reducible] noncomputable def ec23643_6659_1_174 :
    Nat :=
  ec23643_6659_1_97 ec23643_6659_1_65

@[reducible] noncomputable def ec23643_6659_1_175 :
    Nat :=
  Nat.add ec23643_6659_1_77 ec23643_6659_1_86

@[reducible] noncomputable def ec23643_6659_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_172

@[reducible] noncomputable def ec23643_6659_1_177 :
    Nat :=
  ec23643_6659_1_99 ec23643_6659_1_78

@[reducible] noncomputable def ec23643_6659_1_178 :
    Nat :=
  ec23643_6659_1_97 ec23643_6659_1_78

@[reducible] noncomputable def ec23643_6659_1_179 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_6659_1_176

@[reducible] noncomputable def ec23643_6659_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_6659_1_176

@[reducible] noncomputable def ec23643_6659_1_182 :
    Nat :=
  Nat.add ec23643_6659_1_107 ec23643_6659_1_85

@[reducible] noncomputable def ec23643_6659_1_183 :
    Nat :=
  Nat.add ec23643_6659_1_80 ec23643_6659_1_106

@[reducible] noncomputable def ec23643_6659_1_184 :
    Nat :=
  Nat.add ec23643_6659_1_104 ec23643_6659_1_81

@[reducible] noncomputable def ec23643_6659_1_185 :
    Nat :=
  ec23643_6659_1_180 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_186 :
    Nat :=
  ec23643_6659_1_179 (nat_lit 1)

@[reducible] noncomputable def ec23643_6659_1_188 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_1

@[reducible] noncomputable def ec23643_6659_1_189 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_6659_1_186

@[reducible] noncomputable def ec23643_6659_1_190 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec23643_6659_1_185

@[reducible] noncomputable def ec23643_6659_1_191 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec23643_6659_1_186

@[reducible] noncomputable def ec23643_6659_1_192 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_6659_1_186

@[reducible] noncomputable def ec23643_6659_1_193 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_1

@[reducible] noncomputable def ec23643_6659_1_194 :
    Nat :=
  Nat.add ec23643_6659_1_93 ec23643_6659_1_109

@[reducible] noncomputable def ec23643_6659_1_195 :
    Nat :=
  ec23643_6659_1_10 ec23643_6659_1_183

@[reducible] noncomputable def ec23643_6659_1_196 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec23643_6659_1_184

@[reducible] noncomputable def ec23643_6659_1_197 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_18

@[reducible] noncomputable def ec23643_6659_1_198 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_6659_1_193

@[reducible] noncomputable def ec23643_6659_1_199 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_18

@[reducible] noncomputable def ec23643_6659_1_200 :
    Nat :=
  Nat.add ec23643_6659_1_87 ec23643_6659_1_135

@[reducible] noncomputable def ec23643_6659_1_201 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_6659_1_188

@[reducible] noncomputable def ec23643_6659_1_202 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 90669067536215713904394239)) ec23643_6659_1_189

@[reducible] noncomputable def ec23643_6659_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec23643_6659_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec23643_6659_1_11 ec23643_6659_1_134 ec23643_6659_1_63

@[reducible] noncomputable def ec23643_6659_1_204 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_27

@[reducible] noncomputable def ec23643_6659_1_205 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_27

@[reducible] noncomputable def ec23643_6659_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_6659_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) ec23643_6659_1_8 ec23643_6659_1_134 ec23643_6659_1_73

@[reducible] noncomputable def ec23643_6659_1_207 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 362676270144862855760445360) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 362676270144862855760445360) ec23643_6659_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 362676270144862855760445360) ec23643_6659_1_1 ec23643_6659_1_134 ec23643_6659_1_62

@[reducible] noncomputable def ec23643_6659_1_208 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec23643_6659_1_200

@[reducible] noncomputable def ec23643_6659_1_211 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_49

@[reducible] noncomputable def ec23643_6659_1_212 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_49

@[reducible] noncomputable def ec23643_6659_1_213 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_69

@[reducible] noncomputable def ec23643_6659_1_214 :
    Nat :=
  Nat.add ec23643_6659_1_137 ec23643_6659_1_119

@[reducible] noncomputable def ec23643_6659_1_215 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_69

@[reducible] noncomputable def ec23643_6659_1_216 :
    Nat :=
  Nat.add ec23643_6659_1_121 ec23643_6659_1_138

@[reducible] noncomputable def ec23643_6659_1_217 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_6659_1_215

@[reducible] noncomputable def ec23643_6659_1_218 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_79

@[reducible] noncomputable def ec23643_6659_1_219 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_79

@[reducible] noncomputable def ec23643_6659_1_220 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_6659_1_213

@[reducible] noncomputable def ec23643_6659_1_223 :
    Nat :=
  ec23643_6659_1_3 ec23643_6659_1_216

@[reducible] noncomputable def ec23643_6659_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_6659_1_14 ec23643_6659_1_203

@[reducible] noncomputable def ec23643_6659_1_229 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_94

@[reducible] noncomputable def ec23643_6659_1_230 :
    Nat :=
  Nat.add ec23643_6659_1_152 ec23643_6659_1_136

@[reducible] noncomputable def ec23643_6659_1_232 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_94

@[reducible] noncomputable def ec23643_6659_1_235 :
    Nat :=
  Nat.add ec23643_6659_1_118 ec23643_6659_1_168

@[reducible] noncomputable def ec23643_6659_1_238 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_108

@[reducible] noncomputable def ec23643_6659_1_240 :
    Nat :=
  Nat.add ec23643_6659_1_182 ec23643_6659_1_90

@[reducible] noncomputable def ec23643_6659_1_241 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_108

@[reducible] noncomputable def ec23643_6659_1_242 :
    Nat :=
  ec23643_6659_1_12 ec23643_6659_1_235

@[reducible] noncomputable def ec23643_6659_1_243 :
    Nat :=
  ec23643_6659_1_12 ec23643_6659_1_230

@[reducible] noncomputable def ec23643_6659_1_245 :
    Nat :=
  Nat.add ec23643_6659_1_173 ec23643_6659_1_139

@[reducible] noncomputable def ec23643_6659_1_246 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_116

@[reducible] noncomputable def ec23643_6659_1_247 :
    Nat :=
  Nat.add ec23643_6659_1_167 ec23643_6659_1_148

@[reducible] noncomputable def ec23643_6659_1_248 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_116

@[reducible] noncomputable def ec23643_6659_1_250 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_131

@[reducible] noncomputable def ec23643_6659_1_251 :
    Nat :=
  Nat.add ec23643_6659_1_195 ec23643_6659_1_98

@[reducible] noncomputable def ec23643_6659_1_252 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_131

@[reducible] noncomputable def ec23643_6659_1_253 :
    Nat :=
  Nat.add ec23643_6659_1_174 ec23643_6659_1_156

@[reducible] noncomputable def ec23643_6659_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_6659_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec23643_6659_1_20 ec23643_6659_1_134 ec23643_6659_1_160

@[reducible] noncomputable def ec23643_6659_1_258 :
    Nat :=
  ec23643_6659_1_12 ec23643_6659_1_247

@[reducible] noncomputable def ec23643_6659_1_260 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_146

@[reducible] noncomputable def ec23643_6659_1_261 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_146

@[reducible] noncomputable def ec23643_6659_1_262 :
    Nat :=
  Nat.add ec23643_6659_1_114 ec23643_6659_1_196

@[reducible] noncomputable def ec23643_6659_1_263 :
    Nat :=
  Nat.add ec23643_6659_1_154 ec23643_6659_1_177

@[reducible] noncomputable def ec23643_6659_1_264 :
    Nat :=
  ec23643_6659_1_7 ec23643_6659_1_253

@[reducible] noncomputable def ec23643_6659_1_265 :
    Nat :=
  Nat.add ec23643_6659_1_133 ec23643_6659_1_194

@[reducible] noncomputable def ec23643_6659_1_266 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_165

@[reducible] noncomputable def ec23643_6659_1_267 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_165

@[reducible] noncomputable def ec23643_6659_1_268 :
    Nat :=
  ec23643_6659_1_7 ec23643_6659_1_263

@[reducible] noncomputable def ec23643_6659_1_270 :
    Nat :=
  ec23643_6659_1_180 ec23643_6659_1_172

@[reducible] noncomputable def ec23643_6659_1_271 :
    Nat :=
  Nat.mul (nat_lit 65536) ec23643_6659_1_266

@[reducible] noncomputable def ec23643_6659_1_272 :
    Nat :=
  ec23643_6659_1_179 ec23643_6659_1_172

@[reducible] noncomputable def ec23643_6659_1_273 :
    Nat :=
  ec23643_6659_1_3 ec23643_6659_1_265

@[reducible] noncomputable def ec23643_6659_1_274 :
    Nat → Nat :=
  Nat.add ec23643_6659_1_273

@[reducible] noncomputable def ec23643_6659_1_284 :
    Nat :=
  Nat.add ec23643_6659_1_198 ec23643_6659_1_192

@[reducible] noncomputable def ec23643_6659_1_287 :
    Nat :=
  Nat.add ec23643_6659_1_243 ec23643_6659_1_140

@[reducible] noncomputable def ec23643_6659_1_289 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32767)) ec23643_6659_1_284

@[reducible] noncomputable def ec23643_6659_1_293 :
    Nat :=
  Nat.add ec23643_6659_1_204 ec23643_6659_1_211

@[reducible] noncomputable def ec23643_6659_1_294 :
    Nat :=
  Nat.add ec23643_6659_1_178 ec23643_6659_1_245

@[reducible] noncomputable def ec23643_6659_1_295 :
    Nat :=
  Nat.add ec23643_6659_1_205 ec23643_6659_1_217

@[reducible] noncomputable def ec23643_6659_1_296 :
    Nat :=
  ec23643_6659_1_7 ec23643_6659_1_294

@[reducible] noncomputable def ec23643_6659_1_297 :
    Nat :=
  Nat.add ec23643_6659_1_223 ec23643_6659_1_208

@[reducible] noncomputable def ec23643_6659_1_299 :
    Nat → Nat :=
  Nat.add ec23643_6659_1_297

@[reducible] noncomputable def ec23643_6659_1_300 :
    Nat :=
  ec23643_6659_1_2 ec23643_6659_1_295

@[reducible] noncomputable def ec23643_6659_1_301 :
    Nat :=
  Nat.add ec23643_6659_1_190 ec23643_6659_1_252

@[reducible] noncomputable def ec23643_6659_1_303 :
    Nat :=
  Nat.add ec23643_6659_1_261 ec23643_6659_1_191

@[reducible] noncomputable def ec23643_6659_1_304 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4915179)) ec23643_6659_1_301

@[reducible] noncomputable def ec23643_6659_1_305 :
    Nat :=
  Nat.add ec23643_6659_1_219 ec23643_6659_1_229

@[reducible] noncomputable def ec23643_6659_1_306 :
    Nat :=
  ec23643_6659_1_274 ec23643_6659_1_182

@[reducible] noncomputable def ec23643_6659_1_307 :
    Nat :=
  Nat.add ec23643_6659_1_270 ec23643_6659_1_199

@[reducible] noncomputable def ec23643_6659_1_308 :
    Nat :=
  Nat.add ec23643_6659_1_248 ec23643_6659_1_218

@[reducible] noncomputable def ec23643_6659_1_309 :
    Nat :=
  Nat.add ec23643_6659_1_272 ec23643_6659_1_201

@[reducible] noncomputable def ec23643_6659_1_310 :
    Nat :=
  Nat.add ec23643_6659_1_214 ec23643_6659_1_258

@[reducible] noncomputable def ec23643_6659_1_311 :
    Nat :=
  ec23643_6659_1_2 ec23643_6659_1_307

@[reducible] noncomputable def ec23643_6659_1_313 :
    Nat :=
  Nat.add ec23643_6659_1_232 ec23643_6659_1_252

@[reducible] noncomputable def ec23643_6659_1_324 :
    Nat :=
  Nat.add ec23643_6659_1_220 ec23643_6659_1_267

@[reducible] noncomputable def ec23643_6659_1_325 :
    Nat :=
  ec23643_6659_1_2 ec23643_6659_1_313

@[reducible] noncomputable def ec23643_6659_1_326 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 327679)) ec23643_6659_1_324

@[reducible] noncomputable def ec23643_6659_1_327 :
    Nat :=
  Nat.add ec23643_6659_1_260 ec23643_6659_1_246

@[reducible] noncomputable def ec23643_6659_1_328 :
    Nat :=
  Nat.add ec23643_6659_1_242 ec23643_6659_1_264

@[reducible] noncomputable def ec23643_6659_1_329 :
    Nat :=
  ec23643_6659_1_274 ec23643_6659_1_240

@[reducible] noncomputable def ec23643_6659_1_330 :
    Nat :=
  ec23643_6659_1_2 ec23643_6659_1_327

@[reducible] noncomputable def ec23643_6659_1_332 :
    Nat :=
  Nat.add ec23643_6659_1_197 ec23643_6659_1_293

@[reducible] noncomputable def ec23643_6659_1_333 :
    Nat :=
  ec23643_6659_1_2 ec23643_6659_1_332

@[reducible] noncomputable def ec23643_6659_1_335 :
    Nat :=
  Nat.add ec23643_6659_1_202 ec23643_6659_1_300

@[reducible] noncomputable def ec23643_6659_1_339 :
    Nat :=
  Nat.add ec23643_6659_1_212 ec23643_6659_1_305

@[reducible] noncomputable def ec23643_6659_1_340 :
    Nat :=
  ec23643_6659_1_2 ec23643_6659_1_339

@[reducible] noncomputable def ec23643_6659_1_341 :
    Nat :=
  Nat.add ec23643_6659_1_268 ec23643_6659_1_296

@[reducible] noncomputable def ec23643_6659_1_342 :
    Nat :=
  Nat.add ec23643_6659_1_308 ec23643_6659_1_241

@[reducible] noncomputable def ec23643_6659_1_343 :
    Nat :=
  Nat.add ec23643_6659_1_238 ec23643_6659_1_309

@[reducible] noncomputable def ec23643_6659_1_344 :
    Nat :=
  ec23643_6659_1_2 ec23643_6659_1_343

@[reducible] noncomputable def ec23643_6659_1_345 :
    Nat :=
  ec23643_6659_1_2 ec23643_6659_1_342

@[reducible] noncomputable def ec23643_6659_1_346 :
    Nat :=
  Nat.add ec23643_6659_1_271 ec23643_6659_1_303

@[reducible] noncomputable def ec23643_6659_1_347 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec23643_6659_1_346

@[reducible] noncomputable def ec23643_6659_1_350 :
    Nat :=
  Nat.add ec23643_6659_1_287 ec23643_6659_1_310

@[reducible] noncomputable def ec23643_6659_1_354 :
    Nat :=
  Nat.add ec23643_6659_1_289 ec23643_6659_1_335

@[reducible] noncomputable def ec23643_6659_1_355 :
    Nat :=
  Nat.add ec23643_6659_1_333 ec23643_6659_1_304

@[reducible] noncomputable def ec23643_6659_1_369 :
    Nat :=
  Nat.add ec23643_6659_1_330 ec23643_6659_1_326

@[reducible] noncomputable def ec23643_6659_1_371 :
    Nat :=
  Nat.add ec23643_6659_1_344 ec23643_6659_1_311

@[reducible] noncomputable def ec23643_6659_1_372 :
    Nat :=
  Nat.add ec23643_6659_1_328 ec23643_6659_1_341

@[reducible] noncomputable def ec23643_6659_1_376 :
    Nat :=
  Nat.add ec23643_6659_1_340 ec23643_6659_1_345

@[reducible] noncomputable def ec23643_6659_1_379 :
    Nat :=
  Nat.add ec23643_6659_1_325 ec23643_6659_1_369

@[reducible] noncomputable def ec23643_6659_1_395 :
    Nat :=
  Nat.add ec23643_6659_1_347 ec23643_6659_1_376

@[reducible] noncomputable def ec23643_6659_1_396 :
    Nat :=
  Nat.add ec23643_6659_1_355 ec23643_6659_1_371

@[reducible] noncomputable def ec23643_6659_1_400 :
    Nat :=
  Nat.add ec23643_6659_1_354 ec23643_6659_1_379

@[reducible] noncomputable def ec23643_6659_1_421 :
    Nat :=
  Nat.add ec23643_6659_1_395 ec23643_6659_1_396

@[reducible] noncomputable def ec23643_7481_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_13 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec23643_7481_1_12

@[reducible] noncomputable def ec23643_7481_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) ec23643_7481_1_20

@[reducible] noncomputable def ec23643_7481_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_7481_1_15

@[reducible] noncomputable def ec23643_7481_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_3

@[reducible] noncomputable def ec23643_7481_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec23643_7481_1_16

@[reducible] noncomputable def ec23643_7481_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec23643_7481_1_6

@[reducible] noncomputable def ec23643_7481_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_7481_1_7

@[reducible] noncomputable def ec23643_7481_1_35 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_7481_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_7481_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec23643_7481_1_15

@[reducible] noncomputable def ec23643_7481_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec23643_7481_1_4

@[reducible] noncomputable def ec23643_7481_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_7481_1_2

@[reducible] noncomputable def ec23643_7481_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_32

@[reducible] noncomputable def ec23643_7481_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_29

@[reducible] noncomputable def ec23643_7481_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_33

@[reducible] noncomputable def ec23643_7481_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_32

@[reducible] noncomputable def ec23643_7481_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_27

@[reducible] noncomputable def ec23643_7481_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_27

@[reducible] noncomputable def ec23643_7481_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_33

@[reducible] noncomputable def ec23643_7481_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_29

@[reducible] noncomputable def ec23643_7481_1_51 :
    Nat :=
  ec23643_7481_1_45 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_52 :
    Nat :=
  ec23643_7481_1_47 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_53 :
    Nat :=
  ec23643_7481_1_48 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_7481_1_29

@[reducible] noncomputable def ec23643_7481_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_7481_1_34

@[reducible] noncomputable def ec23643_7481_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) ec23643_7481_1_28

@[reducible] noncomputable def ec23643_7481_1_58 :
    Nat :=
  ec23643_7481_1_46 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_59 :
    Nat :=
  ec23643_7481_1_42 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_30

@[reducible] noncomputable def ec23643_7481_1_61 :
    Nat :=
  ec23643_7481_1_44 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_62 :
    Nat :=
  ec23643_7481_1_43 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_63 :
    Nat :=
  ec23643_7481_1_41 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_7481_1_39

@[reducible] noncomputable def ec23643_7481_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec23643_7481_1_38

@[reducible] noncomputable def ec23643_7481_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_65

@[reducible] noncomputable def ec23643_7481_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_54

@[reducible] noncomputable def ec23643_7481_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_54

@[reducible] noncomputable def ec23643_7481_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_65

@[reducible] noncomputable def ec23643_7481_1_79 :
    Nat :=
  ec23643_7481_1_76 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_81 :
    Nat :=
  ec23643_7481_1_43 ec23643_7481_1_6

@[reducible] noncomputable def ec23643_7481_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_60

@[reducible] noncomputable def ec23643_7481_1_83 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_7481_1_53

@[reducible] noncomputable def ec23643_7481_1_84 :
    Nat :=
  ec23643_7481_1_77 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_85 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_7481_1_58

@[reducible] noncomputable def ec23643_7481_1_86 :
    Nat :=
  ec23643_7481_1_46 ec23643_7481_1_12

@[reducible] noncomputable def ec23643_7481_1_87 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_7481_1_61

@[reducible] noncomputable def ec23643_7481_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) ec23643_7481_1_57

@[reducible] noncomputable def ec23643_7481_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_7481_1_56

@[reducible] noncomputable def ec23643_7481_1_90 :
    Nat :=
  ec23643_7481_1_68 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_91 :
    Nat :=
  ec23643_7481_1_48 ec23643_7481_1_15

@[reducible] noncomputable def ec23643_7481_1_92 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_7481_1_62

@[reducible] noncomputable def ec23643_7481_1_93 :
    Nat :=
  ec23643_7481_1_44 ec23643_7481_1_16

@[reducible] noncomputable def ec23643_7481_1_95 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_7481_1_52

@[reducible] noncomputable def ec23643_7481_1_96 :
    Nat :=
  ec23643_7481_1_41 ec23643_7481_1_16

@[reducible] noncomputable def ec23643_7481_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_7481_1_64

@[reducible] noncomputable def ec23643_7481_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_97

@[reducible] noncomputable def ec23643_7481_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_97

@[reducible] noncomputable def ec23643_7481_1_102 :
    Nat :=
  Nat.mul (nat_lit 4) ec23643_7481_1_86

@[reducible] noncomputable def ec23643_7481_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) ec23643_7481_1_88

@[reducible] noncomputable def ec23643_7481_1_104 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_7481_1_96

@[reducible] noncomputable def ec23643_7481_1_105 :
    Nat :=
  ec23643_7481_1_100 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640))

@[reducible] noncomputable def ec23643_7481_1_107 :
    Nat :=
  ec23643_7481_1_71 ec23643_7481_1_15

@[reducible] noncomputable def ec23643_7481_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_7481_1_89

@[reducible] noncomputable def ec23643_7481_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 166000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 166000) (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 166000))

@[reducible] noncomputable def ec23643_7481_1_110 :
    Nat :=
  ec23643_7481_1_68 ec23643_7481_1_4

@[reducible] noncomputable def ec23643_7481_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812))

@[reducible] noncomputable def ec23643_7481_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_82

@[reducible] noncomputable def ec23643_7481_1_113 :
    Nat :=
  ec23643_7481_1_77 ec23643_7481_1_4

@[reducible] noncomputable def ec23643_7481_1_114 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_7481_1_90

@[reducible] noncomputable def ec23643_7481_1_115 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 145600))

@[reducible] noncomputable def ec23643_7481_1_116 :
    Nat :=
  ec23643_7481_1_76 ec23643_7481_1_15

@[reducible] noncomputable def ec23643_7481_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec23643_7481_1_118 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_7481_1_91

@[reducible] noncomputable def ec23643_7481_1_119 :
    Nat :=
  ec23643_7481_1_98 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_120 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 239934955492332774293504200))

@[reducible] noncomputable def ec23643_7481_1_122 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec23643_7481_1_92

@[reducible] noncomputable def ec23643_7481_1_123 :
    Nat :=
  ec23643_7481_1_71 ec23643_7481_1_29

@[reducible] noncomputable def ec23643_7481_1_124 :
    Nat :=
  ec23643_7481_1_100 ec23643_7481_1_2

@[reducible] noncomputable def ec23643_7481_1_125 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_7481_1_119

@[reducible] noncomputable def ec23643_7481_1_126 :
    Nat :=
  ec23643_7481_1_77 ec23643_7481_1_38

@[reducible] noncomputable def ec23643_7481_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_7481_1_108

@[reducible] noncomputable def ec23643_7481_1_128 :
    Nat :=
  ec23643_7481_1_76 ec23643_7481_1_29

@[reducible] noncomputable def ec23643_7481_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_112

@[reducible] noncomputable def ec23643_7481_1_130 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_7481_1_110

@[reducible] noncomputable def ec23643_7481_1_131 :
    Nat :=
  Nat.mul (nat_lit 200) ec23643_7481_1_105

@[reducible] noncomputable def ec23643_7481_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) ec23643_7481_1_103

@[reducible] noncomputable def ec23643_7481_1_133 :
    Nat :=
  ec23643_7481_1_98 ec23643_7481_1_2

@[reducible] noncomputable def ec23643_7481_1_134 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_7481_1_119

@[reducible] noncomputable def ec23643_7481_1_135 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_7481_1_116

@[reducible] noncomputable def ec23643_7481_1_136 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_7481_1_128

@[reducible] noncomputable def ec23643_7481_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_129

@[reducible] noncomputable def ec23643_7481_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_7481_1_127

@[reducible] noncomputable def ec23643_7481_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) ec23643_7481_1_132

@[reducible] noncomputable def ec23643_7481_1_140 :
    Nat :=
  Nat.add ec23643_7481_1_124 (nat_lit 0)

@[reducible] noncomputable def ec23643_7481_1_141 :
    Nat :=
  ec23643_7481_1_100 ec23643_7481_1_39

@[reducible] noncomputable def ec23643_7481_1_142 :
    Nat :=
  ec23643_7481_1_98 ec23643_7481_1_39

@[reducible] noncomputable def ec23643_7481_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_138

@[reducible] noncomputable def ec23643_7481_1_144 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1551)) ec23643_7481_1_125

@[reducible] noncomputable def ec23643_7481_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_139

@[reducible] noncomputable def ec23643_7481_1_147 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_138

@[reducible] noncomputable def ec23643_7481_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_139

@[reducible] noncomputable def ec23643_7481_1_152 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_7481_1_141

@[reducible] noncomputable def ec23643_7481_1_153 :
    Nat :=
  ec23643_7481_1_148 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_154 :
    Nat :=
  ec23643_7481_1_98 ec23643_7481_1_64

@[reducible] noncomputable def ec23643_7481_1_155 :
    Nat :=
  ec23643_7481_1_143 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_156 :
    Nat :=
  ec23643_7481_1_146 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_157 :
    Nat :=
  Nat.mul (nat_lit 64) ec23643_7481_1_142

@[reducible] noncomputable def ec23643_7481_1_158 :
    Nat :=
  ec23643_7481_1_147 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_137

@[reducible] noncomputable def ec23643_7481_1_162 :
    Nat :=
  ec23643_7481_1_8 ec23643_7481_1_140

@[reducible] noncomputable def ec23643_7481_1_164 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_7481_1_156

@[reducible] noncomputable def ec23643_7481_1_165 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_7481_1_155

@[reducible] noncomputable def ec23643_7481_1_166 :
    Nat :=
  ec23643_7481_1_146 ec23643_7481_1_20

@[reducible] noncomputable def ec23643_7481_1_167 :
    Nat :=
  ec23643_7481_1_147 ec23643_7481_1_7

@[reducible] noncomputable def ec23643_7481_1_168 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_7481_1_153

@[reducible] noncomputable def ec23643_7481_1_169 :
    Nat :=
  Nat.add ec23643_7481_1_95 ec23643_7481_1_81

@[reducible] noncomputable def ec23643_7481_1_170 :
    Nat :=
  Nat.add ec23643_7481_1_51 ec23643_7481_1_102

@[reducible] noncomputable def ec23643_7481_1_172 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_7481_1_153

@[reducible] noncomputable def ec23643_7481_1_173 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_7481_1_155

@[reducible] noncomputable def ec23643_7481_1_174 :
    Nat :=
  ec23643_7481_1_143 ec23643_7481_1_7

@[reducible] noncomputable def ec23643_7481_1_175 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_7481_1_158

@[reducible] noncomputable def ec23643_7481_1_178 :
    Nat :=
  ec23643_7481_1_148 ec23643_7481_1_20

@[reducible] noncomputable def ec23643_7481_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_159

@[reducible] noncomputable def ec23643_7481_1_181 :
    Nat :=
  Nat.add ec23643_7481_1_59 ec23643_7481_1_118

@[reducible] noncomputable def ec23643_7481_1_186 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_7481_1_166

@[reducible] noncomputable def ec23643_7481_1_187 :
    Nat :=
  ec23643_7481_1_147 ec23643_7481_1_34

@[reducible] noncomputable def ec23643_7481_1_189 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_7481_1_178

@[reducible] noncomputable def ec23643_7481_1_190 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_7481_1_174

@[reducible] noncomputable def ec23643_7481_1_191 :
    Nat :=
  ec23643_7481_1_143 ec23643_7481_1_34

@[reducible] noncomputable def ec23643_7481_1_192 :
    Nat :=
  ec23643_7481_1_146 ec23643_7481_1_28

@[reducible] noncomputable def ec23643_7481_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_180

@[reducible] noncomputable def ec23643_7481_1_194 :
    Nat :=
  ec23643_7481_1_148 ec23643_7481_1_28

@[reducible] noncomputable def ec23643_7481_1_195 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_7481_1_167

@[reducible] noncomputable def ec23643_7481_1_196 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39929)) ec23643_7481_1_172

@[reducible] noncomputable def ec23643_7481_1_200 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 34929)) ec23643_7481_1_173

@[reducible] noncomputable def ec23643_7481_1_201 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_7481_1_191

@[reducible] noncomputable def ec23643_7481_1_202 :
    Nat :=
  ec23643_7481_1_143 ec23643_7481_1_56

@[reducible] noncomputable def ec23643_7481_1_204 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_7481_1_187

@[reducible] noncomputable def ec23643_7481_1_205 :
    Nat :=
  Nat.add ec23643_7481_1_114 ec23643_7481_1_113

@[reducible] noncomputable def ec23643_7481_1_207 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_7481_1_194

@[reducible] noncomputable def ec23643_7481_1_209 :
    Nat :=
  ec23643_7481_1_148 ec23643_7481_1_57

@[reducible] noncomputable def ec23643_7481_1_210 :
    Nat :=
  ec23643_7481_1_146 ec23643_7481_1_57

@[reducible] noncomputable def ec23643_7481_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_193

@[reducible] noncomputable def ec23643_7481_1_212 :
    Nat :=
  ec23643_7481_1_147 ec23643_7481_1_56

@[reducible] noncomputable def ec23643_7481_1_216 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_7481_1_192

@[reducible] noncomputable def ec23643_7481_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_7481_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec23643_7481_1_2 ec23643_7481_1_78 ec23643_7481_1_106

@[reducible] noncomputable def ec23643_7481_1_224 :
    Nat :=
  ec23643_7481_1_147 ec23643_7481_1_89

@[reducible] noncomputable def ec23643_7481_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_211

@[reducible] noncomputable def ec23643_7481_1_229 :
    Nat :=
  Nat.add ec23643_7481_1_107 ec23643_7481_1_123

@[reducible] noncomputable def ec23643_7481_1_230 :
    Nat :=
  ec23643_7481_1_146 ec23643_7481_1_88

@[reducible] noncomputable def ec23643_7481_1_232 :
    Nat :=
  ec23643_7481_1_148 ec23643_7481_1_88

@[reducible] noncomputable def ec23643_7481_1_233 :
    Nat :=
  ec23643_7481_1_143 ec23643_7481_1_89

@[reducible] noncomputable def ec23643_7481_1_234 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec23643_7481_1_205

@[reducible] noncomputable def ec23643_7481_1_238 :
    Nat :=
  Nat.add ec23643_7481_1_130 ec23643_7481_1_126

@[reducible] noncomputable def ec23643_7481_1_240 :
    Nat :=
  ec23643_7481_1_146 ec23643_7481_1_103

@[reducible] noncomputable def ec23643_7481_1_241 :
    Nat :=
  ec23643_7481_1_147 ec23643_7481_1_108

@[reducible] noncomputable def ec23643_7481_1_242 :
    Nat :=
  ec23643_7481_1_148 ec23643_7481_1_103

@[reducible] noncomputable def ec23643_7481_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_226

@[reducible] noncomputable def ec23643_7481_1_244 :
    Nat :=
  ec23643_7481_1_143 ec23643_7481_1_108

@[reducible] noncomputable def ec23643_7481_1_250 :
    Nat :=
  ec23643_7481_1_148 ec23643_7481_1_132

@[reducible] noncomputable def ec23643_7481_1_251 :
    Nat :=
  ec23643_7481_1_143 ec23643_7481_1_127

@[reducible] noncomputable def ec23643_7481_1_253 :
    Nat :=
  ec23643_7481_1_147 ec23643_7481_1_127

@[reducible] noncomputable def ec23643_7481_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_243

@[reducible] noncomputable def ec23643_7481_1_257 :
    Nat :=
  Nat.add ec23643_7481_1_152 ec23643_7481_1_134

@[reducible] noncomputable def ec23643_7481_1_259 :
    Nat :=
  Nat.add ec23643_7481_1_131 ec23643_7481_1_154

@[reducible] noncomputable def ec23643_7481_1_260 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_254

@[reducible] noncomputable def ec23643_7481_1_262 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_260

@[reducible] noncomputable def ec23643_7481_1_264 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec23643_7481_1_257

@[reducible] noncomputable def ec23643_7481_1_265 :
    Nat :=
  ec23643_7481_1_8 ec23643_7481_1_259

@[reducible] noncomputable def ec23643_7481_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_262

@[reducible] noncomputable def ec23643_7481_1_267 :
    Nat :=
  Nat.add ec23643_7481_1_229 ec23643_7481_1_79

@[reducible] noncomputable def ec23643_7481_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec23643_7481_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec23643_7481_1_16 ec23643_7481_1_188 ec23643_7481_1_117

@[reducible] noncomputable def ec23643_7481_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) ec23643_7481_1_3 ec23643_7481_1_188 ec23643_7481_1_120

@[reducible] noncomputable def ec23643_7481_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 166000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) ec23643_7481_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 166000) ec23643_7481_1_20 ec23643_7481_1_188 ec23643_7481_1_109

@[reducible] noncomputable def ec23643_7481_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_266

@[reducible] noncomputable def ec23643_7481_1_272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) ec23643_7481_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) ec23643_7481_1_7 ec23643_7481_1_188 ec23643_7481_1_115

@[reducible] noncomputable def ec23643_7481_1_273 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_271

@[reducible] noncomputable def ec23643_7481_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_273

@[reducible] noncomputable def ec23643_7481_1_276 :
    Nat :=
  Nat.add ec23643_7481_1_186 ec23643_7481_1_168

@[reducible] noncomputable def ec23643_7481_1_277 :
    Nat :=
  Nat.add ec23643_7481_1_195 ec23643_7481_1_165

@[reducible] noncomputable def ec23643_7481_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_275

@[reducible] noncomputable def ec23643_7481_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268

@[reducible] noncomputable def ec23643_7481_1_284 :
    Nat :=
  Nat.add ec23643_7481_1_210 ec23643_7481_1_194

@[reducible] noncomputable def ec23643_7481_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_279

@[reducible] noncomputable def ec23643_7481_1_288 :
    Nat :=
  Nat.add ec23643_7481_1_175 ec23643_7481_1_233

@[reducible] noncomputable def ec23643_7481_1_289 :
    Nat :=
  Nat.add ec23643_7481_1_212 ec23643_7481_1_191

@[reducible] noncomputable def ec23643_7481_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_286

@[reducible] noncomputable def ec23643_7481_1_291 :
    Nat :=
  Nat.add ec23643_7481_1_164 ec23643_7481_1_242

@[reducible] noncomputable def ec23643_7481_1_292 :
    Nat :=
  ec23643_7481_1_19 ec23643_7481_1_288

@[reducible] noncomputable def ec23643_7481_1_293 :
    Nat :=
  ec23643_7481_1_19 ec23643_7481_1_289

@[reducible] noncomputable def ec23643_7481_1_294 :
    Nat :=
  ec23643_7481_1_11 ec23643_7481_1_284

@[reducible] noncomputable def ec23643_7481_1_295 :
    Nat :=
  Nat.add ec23643_7481_1_230 ec23643_7481_1_207

@[reducible] noncomputable def ec23643_7481_1_297 :
    Nat :=
  Nat.add ec23643_7481_1_224 ec23643_7481_1_202

@[reducible] noncomputable def ec23643_7481_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_290

@[reducible] noncomputable def ec23643_7481_1_300 :
    Nat :=
  ec23643_7481_1_11 ec23643_7481_1_291

@[reducible] noncomputable def ec23643_7481_1_302 :
    Nat :=
  Nat.add ec23643_7481_1_136 ec23643_7481_1_267

@[reducible] noncomputable def ec23643_7481_1_303 :
    Nat :=
  Nat.add ec23643_7481_1_265 ec23643_7481_1_144

@[reducible] noncomputable def ec23643_7481_1_304 :
    Nat :=
  Nat.add ec23643_7481_1_251 ec23643_7481_1_190

@[reducible] noncomputable def ec23643_7481_1_305 :
    Nat :=
  Nat.add ec23643_7481_1_240 ec23643_7481_1_209

@[reducible] noncomputable def ec23643_7481_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) ec23643_7481_1_298

@[reducible] noncomputable def ec23643_7481_1_307 :
    Nat :=
  Nat.add ec23643_7481_1_204 ec23643_7481_1_244

@[reducible] noncomputable def ec23643_7481_1_310 :
    Nat :=
  ec23643_7481_1_19 ec23643_7481_1_297

@[reducible] noncomputable def ec23643_7481_1_311 :
    Nat :=
  ec23643_7481_1_17 ec23643_7481_1_295

@[reducible] noncomputable def ec23643_7481_1_312 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306

@[reducible] noncomputable def ec23643_7481_1_313 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306

@[reducible] noncomputable def ec23643_7481_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_7481_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec23643_7481_1_39 ec23643_7481_1_188 ec23643_7481_1_221

@[reducible] noncomputable def ec23643_7481_1_318 :
    Nat :=
  Nat.add ec23643_7481_1_162 ec23643_7481_1_264

@[reducible] noncomputable def ec23643_7481_1_319 :
    Nat :=
  ec23643_7481_1_313 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_321 :
    Nat :=
  Nat.add ec23643_7481_1_216 ec23643_7481_1_250

@[reducible] noncomputable def ec23643_7481_1_322 :
    Nat :=
  Nat.add ec23643_7481_1_253 ec23643_7481_1_201

@[reducible] noncomputable def ec23643_7481_1_323 :
    Nat :=
  ec23643_7481_1_312 (nat_lit 1)

@[reducible] noncomputable def ec23643_7481_1_324 :
    Nat :=
  ec23643_7481_1_17 ec23643_7481_1_307

@[reducible] noncomputable def ec23643_7481_1_325 :
    Nat :=
  ec23643_7481_1_11 ec23643_7481_1_305

@[reducible] noncomputable def ec23643_7481_1_327 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_3

@[reducible] noncomputable def ec23643_7481_1_328 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec23643_7481_1_323

@[reducible] noncomputable def ec23643_7481_1_329 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec23643_7481_1_319

@[reducible] noncomputable def ec23643_7481_1_330 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_3

@[reducible] noncomputable def ec23643_7481_1_331 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_7481_1_319

@[reducible] noncomputable def ec23643_7481_1_332 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_7481_1_319

@[reducible] noncomputable def ec23643_7481_1_334 :
    Nat :=
  ec23643_7481_1_17 ec23643_7481_1_322

@[reducible] noncomputable def ec23643_7481_1_337 :
    Nat :=
  ec23643_7481_1_17 ec23643_7481_1_321

@[reducible] noncomputable def ec23643_7481_1_339 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_30

@[reducible] noncomputable def ec23643_7481_1_340 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_7481_1_327

@[reducible] noncomputable def ec23643_7481_1_341 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_30

@[reducible] noncomputable def ec23643_7481_1_342 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 59983738873083165484482534)) ec23643_7481_1_332

@[reducible] noncomputable def ec23643_7481_1_343 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_60

@[reducible] noncomputable def ec23643_7481_1_345 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_60

@[reducible] noncomputable def ec23643_7481_1_346 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_82

@[reducible] noncomputable def ec23643_7481_1_347 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_82

@[reducible] noncomputable def ec23643_7481_1_349 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_112

@[reducible] noncomputable def ec23643_7481_1_350 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_112

@[reducible] noncomputable def ec23643_7481_1_352 :
    Nat :=
  Nat.add ec23643_7481_1_196 ec23643_7481_1_276

@[reducible] noncomputable def ec23643_7481_1_354 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_129

@[reducible] noncomputable def ec23643_7481_1_356 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_129

@[reducible] noncomputable def ec23643_7481_1_362 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_137

@[reducible] noncomputable def ec23643_7481_1_363 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_137

@[reducible] noncomputable def ec23643_7481_1_365 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_159

@[reducible] noncomputable def ec23643_7481_1_366 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_159

@[reducible] noncomputable def ec23643_7481_1_367 :
    Nat :=
  Nat.mul (nat_lit 65536) ec23643_7481_1_366

@[reducible] noncomputable def ec23643_7481_1_368 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_180

@[reducible] noncomputable def ec23643_7481_1_369 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_180

@[reducible] noncomputable def ec23643_7481_1_370 :
    Nat :=
  Nat.add ec23643_7481_1_293 ec23643_7481_1_200

@[reducible] noncomputable def ec23643_7481_1_371 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_193

@[reducible] noncomputable def ec23643_7481_1_372 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_193

@[reducible] noncomputable def ec23643_7481_1_373 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_211

@[reducible] noncomputable def ec23643_7481_1_375 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_211

@[reducible] noncomputable def ec23643_7481_1_376 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_226

@[reducible] noncomputable def ec23643_7481_1_377 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_226

@[reducible] noncomputable def ec23643_7481_1_379 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_243

@[reducible] noncomputable def ec23643_7481_1_380 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_243

@[reducible] noncomputable def ec23643_7481_1_381 :
    Nat :=
  Nat.add ec23643_7481_1_241 ec23643_7481_1_304

@[reducible] noncomputable def ec23643_7481_1_382 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_7481_1_377

@[reducible] noncomputable def ec23643_7481_1_383 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_254

@[reducible] noncomputable def ec23643_7481_1_385 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_254

@[reducible] noncomputable def ec23643_7481_1_386 :
    Nat :=
  ec23643_7481_1_17 ec23643_7481_1_381

@[reducible] noncomputable def ec23643_7481_1_387 :
    Nat → Nat :=
  Nat.add ec23643_7481_1_385

@[reducible] noncomputable def ec23643_7481_1_389 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_260

@[reducible] noncomputable def ec23643_7481_1_391 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_260

@[reducible] noncomputable def ec23643_7481_1_393 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_262

@[reducible] noncomputable def ec23643_7481_1_394 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_262

@[reducible] noncomputable def ec23643_7481_1_395 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_7481_1_391

@[reducible] noncomputable def ec23643_7481_1_396 :
    Nat :=
  Nat.mul (nat_lit 65536) ec23643_7481_1_389

@[reducible] noncomputable def ec23643_7481_1_399 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_266

@[reducible] noncomputable def ec23643_7481_1_401 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_266

@[reducible] noncomputable def ec23643_7481_1_406 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_271

@[reducible] noncomputable def ec23643_7481_1_408 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_271

@[reducible] noncomputable def ec23643_7481_1_410 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_7481_1_406

@[reducible] noncomputable def ec23643_7481_1_411 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_273

@[reducible] noncomputable def ec23643_7481_1_412 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_273

@[reducible] noncomputable def ec23643_7481_1_413 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_275

@[reducible] noncomputable def ec23643_7481_1_414 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_7481_1_412

@[reducible] noncomputable def ec23643_7481_1_415 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_275

@[reducible] noncomputable def ec23643_7481_1_416 :
    Nat :=
  Nat.mul (nat_lit 4) ec23643_7481_1_411

@[reducible] noncomputable def ec23643_7481_1_419 :
    Nat :=
  Nat.add ec23643_7481_1_277 ec23643_7481_1_310

@[reducible] noncomputable def ec23643_7481_1_422 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_279

@[reducible] noncomputable def ec23643_7481_1_423 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_279

@[reducible] noncomputable def ec23643_7481_1_425 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_286

@[reducible] noncomputable def ec23643_7481_1_430 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_286

@[reducible] noncomputable def ec23643_7481_1_437 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_290

@[reducible] noncomputable def ec23643_7481_1_438 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_290

@[reducible] noncomputable def ec23643_7481_1_439 :
    Nat :=
  ec23643_7481_1_313 ec23643_7481_1_298

@[reducible] noncomputable def ec23643_7481_1_440 :
    Nat :=
  ec23643_7481_1_312 ec23643_7481_1_298

@[reducible] noncomputable def ec23643_7481_1_441 :
    Nat :=
  Nat.add ec23643_7481_1_292 ec23643_7481_1_334

@[reducible] noncomputable def ec23643_7481_1_442 :
    Nat :=
  Nat.add ec23643_7481_1_325 ec23643_7481_1_300

@[reducible] noncomputable def ec23643_7481_1_443 :
    Nat :=
  Nat.add ec23643_7481_1_311 ec23643_7481_1_337

@[reducible] noncomputable def ec23643_7481_1_444 :
    Nat :=
  Nat.add ec23643_7481_1_340 ec23643_7481_1_331

@[reducible] noncomputable def ec23643_7481_1_445 :
    Nat :=
  Nat.add ec23643_7481_1_294 ec23643_7481_1_352

@[reducible] noncomputable def ec23643_7481_1_449 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49151)) ec23643_7481_1_444

@[reducible] noncomputable def ec23643_7481_1_452 :
    Nat :=
  Nat.add ec23643_7481_1_350 ec23643_7481_1_329

@[reducible] noncomputable def ec23643_7481_1_453 :
    Nat :=
  Nat.add ec23643_7481_1_345 ec23643_7481_1_347

@[reducible] noncomputable def ec23643_7481_1_455 :
    Nat :=
  Nat.add ec23643_7481_1_339 ec23643_7481_1_354

@[reducible] noncomputable def ec23643_7481_1_458 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_455

@[reducible] noncomputable def ec23643_7481_1_461 :
    Nat :=
  Nat.add ec23643_7481_1_369 ec23643_7481_1_343

@[reducible] noncomputable def ec23643_7481_1_462 :
    Nat :=
  Nat.add ec23643_7481_1_319 ec23643_7481_1_379

@[reducible] noncomputable def ec23643_7481_1_464 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_461

@[reducible] noncomputable def ec23643_7481_1_465 :
    Nat :=
  Nat.add ec23643_7481_1_362 ec23643_7481_1_365

@[reducible] noncomputable def ec23643_7481_1_466 :
    Nat :=
  ec23643_7481_1_387 ec23643_7481_1_329

@[reducible] noncomputable def ec23643_7481_1_467 :
    Nat :=
  Nat.add ec23643_7481_1_324 ec23643_7481_1_386

@[reducible] noncomputable def ec23643_7481_1_477 :
    Nat :=
  Nat.add ec23643_7481_1_408 ec23643_7481_1_330

@[reducible] noncomputable def ec23643_7481_1_478 :
    Nat :=
  Nat.add ec23643_7481_1_328 ec23643_7481_1_412

@[reducible] noncomputable def ec23643_7481_1_479 :
    Nat :=
  Nat.add ec23643_7481_1_363 ec23643_7481_1_382

@[reducible] noncomputable def ec23643_7481_1_481 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4915199)) ec23643_7481_1_477

@[reducible] noncomputable def ec23643_7481_1_482 :
    Nat :=
  Nat.add ec23643_7481_1_371 ec23643_7481_1_375

@[reducible] noncomputable def ec23643_7481_1_483 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_479

@[reducible] noncomputable def ec23643_7481_1_484 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3251724)) ec23643_7481_1_478

@[reducible] noncomputable def ec23643_7481_1_488 :
    Nat :=
  ec23643_7481_1_387 ec23643_7481_1_368

@[reducible] noncomputable def ec23643_7481_1_489 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_488

@[reducible] noncomputable def ec23643_7481_1_490 :
    Nat :=
  Nat.add ec23643_7481_1_376 ec23643_7481_1_395

@[reducible] noncomputable def ec23643_7481_1_491 :
    Nat :=
  Nat.add ec23643_7481_1_406 ec23643_7481_1_373

@[reducible] noncomputable def ec23643_7481_1_492 :
    Nat :=
  Nat.add ec23643_7481_1_370 ec23643_7481_1_419

@[reducible] noncomputable def ec23643_7481_1_493 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 163839999)) ec23643_7481_1_490

@[reducible] noncomputable def ec23643_7481_1_494 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_491

@[reducible] noncomputable def ec23643_7481_1_495 :
    Nat :=
  Nat.add ec23643_7481_1_394 ec23643_7481_1_401

@[reducible] noncomputable def ec23643_7481_1_496 :
    Nat :=
  Nat.add ec23643_7481_1_380 ec23643_7481_1_414

@[reducible] noncomputable def ec23643_7481_1_497 :
    Nat :=
  Nat.add ec23643_7481_1_342 ec23643_7481_1_449

@[reducible] noncomputable def ec23643_7481_1_498 :
    Nat :=
  ec23643_7481_1_14 ec23643_7481_1_496

@[reducible] noncomputable def ec23643_7481_1_499 :
    Nat :=
  Nat.add ec23643_7481_1_453 ec23643_7481_1_341

@[reducible] noncomputable def ec23643_7481_1_500 :
    Nat :=
  Nat.add ec23643_7481_1_413 ec23643_7481_1_399

@[reducible] noncomputable def ec23643_7481_1_501 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_499

@[reducible] noncomputable def ec23643_7481_1_503 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_500

@[reducible] noncomputable def ec23643_7481_1_504 :
    Nat :=
  Nat.add ec23643_7481_1_412 ec23643_7481_1_415

@[reducible] noncomputable def ec23643_7481_1_505 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_504

@[reducible] noncomputable def ec23643_7481_1_507 :
    Nat :=
  Nat.add ec23643_7481_1_367 ec23643_7481_1_452

@[reducible] noncomputable def ec23643_7481_1_509 :
    Nat :=
  Nat.add ec23643_7481_1_423 ec23643_7481_1_430

@[reducible] noncomputable def ec23643_7481_1_510 :
    Nat :=
  Nat.add ec23643_7481_1_416 ec23643_7481_1_437

@[reducible] noncomputable def ec23643_7481_1_511 :
    Nat :=
  Nat.add ec23643_7481_1_440 ec23643_7481_1_410

@[reducible] noncomputable def ec23643_7481_1_512 :
    Nat :=
  ec23643_7481_1_14 ec23643_7481_1_507

@[reducible] noncomputable def ec23643_7481_1_514 :
    Nat :=
  Nat.add ec23643_7481_1_438 ec23643_7481_1_422

@[reducible] noncomputable def ec23643_7481_1_515 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_511

@[reducible] noncomputable def ec23643_7481_1_516 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1222549)) ec23643_7481_1_510

@[reducible] noncomputable def ec23643_7481_1_517 :
    Nat :=
  Nat.add ec23643_7481_1_349 ec23643_7481_1_462

@[reducible] noncomputable def ec23643_7481_1_518 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_514

@[reducible] noncomputable def ec23643_7481_1_519 :
    Nat :=
  Nat.add ec23643_7481_1_439 ec23643_7481_1_425

@[reducible] noncomputable def ec23643_7481_1_520 :
    Nat :=
  ec23643_7481_1_14 ec23643_7481_1_517

@[reducible] noncomputable def ec23643_7481_1_521 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_519

@[reducible] noncomputable def ec23643_7481_1_522 :
    Nat :=
  Nat.add ec23643_7481_1_356 ec23643_7481_1_465

@[reducible] noncomputable def ec23643_7481_1_523 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_522

@[reducible] noncomputable def ec23643_7481_1_547 :
    Nat :=
  Nat.add ec23643_7481_1_482 ec23643_7481_1_346

@[reducible] noncomputable def ec23643_7481_1_549 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_547

@[reducible] noncomputable def ec23643_7481_1_550 :
    Nat :=
  Nat.add ec23643_7481_1_442 ec23643_7481_1_443

@[reducible] noncomputable def ec23643_7481_1_555 :
    Nat :=
  Nat.add ec23643_7481_1_396 ec23643_7481_1_466

@[reducible] noncomputable def ec23643_7481_1_556 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24999)) ec23643_7481_1_555

@[reducible] noncomputable def ec23643_7481_1_558 :
    Nat :=
  Nat.add ec23643_7481_1_441 ec23643_7481_1_467

@[reducible] noncomputable def ec23643_7481_1_559 :
    Nat :=
  Nat.add ec23643_7481_1_495 ec23643_7481_1_372

@[reducible] noncomputable def ec23643_7481_1_560 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_559

@[reducible] noncomputable def ec23643_7481_1_565 :
    Nat :=
  Nat.add ec23643_7481_1_509 ec23643_7481_1_393

@[reducible] noncomputable def ec23643_7481_1_566 :
    Nat :=
  ec23643_7481_1_10 ec23643_7481_1_565

@[reducible] noncomputable def ec23643_7481_1_567 :
    Nat :=
  Nat.add ec23643_7481_1_503 ec23643_7481_1_481

@[reducible] noncomputable def ec23643_7481_1_568 :
    Nat :=
  Nat.add ec23643_7481_1_458 ec23643_7481_1_523

@[reducible] noncomputable def ec23643_7481_1_569 :
    Nat :=
  Nat.add ec23643_7481_1_494 ec23643_7481_1_493

@[reducible] noncomputable def ec23643_7481_1_570 :
    Nat :=
  Nat.add ec23643_7481_1_484 ec23643_7481_1_516

@[reducible] noncomputable def ec23643_7481_1_571 :
    Nat :=
  Nat.add ec23643_7481_1_483 ec23643_7481_1_520

@[reducible] noncomputable def ec23643_7481_1_573 :
    Nat :=
  Nat.add ec23643_7481_1_512 ec23643_7481_1_497

@[reducible] noncomputable def ec23643_7481_1_574 :
    Nat :=
  Nat.add ec23643_7481_1_505 ec23643_7481_1_521

@[reducible] noncomputable def ec23643_7481_1_575 :
    Nat :=
  Nat.add ec23643_7481_1_549 ec23643_7481_1_501

@[reducible] noncomputable def ec23643_7481_1_579 :
    Nat :=
  Nat.add ec23643_7481_1_464 ec23643_7481_1_571

@[reducible] noncomputable def ec23643_7481_1_580 :
    Nat :=
  Nat.add ec23643_7481_1_489 ec23643_7481_1_569

@[reducible] noncomputable def ec23643_7481_1_581 :
    Nat :=
  Nat.add ec23643_7481_1_498 ec23643_7481_1_567

@[reducible] noncomputable def ec23643_7481_1_582 :
    Nat :=
  Nat.add ec23643_7481_1_566 ec23643_7481_1_560

@[reducible] noncomputable def ec23643_7481_1_585 :
    Nat :=
  Nat.add ec23643_7481_1_518 ec23643_7481_1_574

@[reducible] noncomputable def ec23643_7481_1_588 :
    Nat :=
  Nat.add ec23643_7481_1_556 ec23643_7481_1_575

@[reducible] noncomputable def ec23643_7481_1_593 :
    Nat :=
  Nat.add ec23643_7481_1_568 ec23643_7481_1_570

@[reducible] noncomputable def ec23643_7481_1_594 :
    Nat :=
  Nat.add ec23643_7481_1_515 ec23643_7481_1_582

@[reducible] noncomputable def ec23643_7481_1_597 :
    Nat :=
  Nat.add ec23643_7481_1_573 ec23643_7481_1_579

@[reducible] noncomputable def ec23643_7481_1_603 :
    Nat :=
  Nat.add ec23643_7481_1_580 ec23643_7481_1_581

@[reducible] noncomputable def ec23643_7481_1_610 :
    Nat :=
  Nat.add ec23643_7481_1_588 ec23643_7481_1_593

@[reducible] noncomputable def ec23643_7481_1_611 :
    Nat :=
  Nat.add ec23643_7481_1_585 ec23643_7481_1_594

@[reducible] noncomputable def ec23643_7481_1_641 :
    Nat :=
  Nat.add ec23643_7481_1_597 ec23643_7481_1_603

@[reducible] noncomputable def ec23643_7481_1_648 :
    Nat :=
  Nat.add ec23643_7481_1_611 ec23643_7481_1_610

@[reducible] noncomputable def ec23643_8471_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294582732) (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_8471_1_3

@[reducible] noncomputable def ec23643_8471_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) ec23643_8471_1_0

@[reducible] noncomputable def ec23643_8471_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec23643_8471_1_12

@[reducible] noncomputable def ec23643_8471_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) ec23643_8471_1_7

@[reducible] noncomputable def ec23643_8471_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec23643_8471_1_9

@[reducible] noncomputable def ec23643_8471_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) ec23643_8471_1_5

@[reducible] noncomputable def ec23643_8471_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec23643_8471_1_16

@[reducible] noncomputable def ec23643_8471_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) ec23643_8471_1_11

@[reducible] noncomputable def ec23643_8471_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_8471_1_18

@[reducible] noncomputable def ec23643_8471_1_36 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec23643_8471_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec23643_8471_1_16

@[reducible] noncomputable def ec23643_8471_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) ec23643_8471_1_17

@[reducible] noncomputable def ec23643_8471_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec23643_8471_1_20

@[reducible] noncomputable def ec23643_8471_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) ec23643_8471_1_2

@[reducible] noncomputable def ec23643_8471_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) ec23643_8471_1_19

@[reducible] noncomputable def ec23643_8471_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) ec23643_8471_1_8

@[reducible] noncomputable def ec23643_8471_1_42 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_11 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) ec23643_8471_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) ec23643_8471_1_11

@[reducible] noncomputable def ec23643_8471_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294582732) ec23643_8471_1_21

@[reducible] noncomputable def ec23643_8471_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_35

@[reducible] noncomputable def ec23643_8471_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_35

@[reducible] noncomputable def ec23643_8471_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_43

@[reducible] noncomputable def ec23643_8471_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_43

@[reducible] noncomputable def ec23643_8471_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_38

@[reducible] noncomputable def ec23643_8471_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_38

@[reducible] noncomputable def ec23643_8471_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) ec23643_8471_1_28

@[reducible] noncomputable def ec23643_8471_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) ec23643_8471_1_39

@[reducible] noncomputable def ec23643_8471_1_59 :
    Nat :=
  ec23643_8471_1_50 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) ec23643_8471_1_34

@[reducible] noncomputable def ec23643_8471_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) ec23643_8471_1_41

@[reducible] noncomputable def ec23643_8471_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_8471_1_27

@[reducible] noncomputable def ec23643_8471_1_63 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) ec23643_8471_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) ec23643_8471_1_34

@[reducible] noncomputable def ec23643_8471_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) ec23643_8471_1_30

@[reducible] noncomputable def ec23643_8471_1_65 :
    Nat :=
  ec23643_8471_1_45 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec23643_8471_1_29

@[reducible] noncomputable def ec23643_8471_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec23643_8471_1_31

@[reducible] noncomputable def ec23643_8471_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) ec23643_8471_1_32

@[reducible] noncomputable def ec23643_8471_1_69 :
    Nat :=
  ec23643_8471_1_54 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_70 :
    Nat :=
  ec23643_8471_1_52 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) ec23643_8471_1_37

@[reducible] noncomputable def ec23643_8471_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec23643_8471_1_33

@[reducible] noncomputable def ec23643_8471_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) ec23643_8471_1_40

@[reducible] noncomputable def ec23643_8471_1_74 :
    Nat :=
  ec23643_8471_1_48 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_67

@[reducible] noncomputable def ec23643_8471_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_66

@[reducible] noncomputable def ec23643_8471_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_71

@[reducible] noncomputable def ec23643_8471_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_64

@[reducible] noncomputable def ec23643_8471_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_73

@[reducible] noncomputable def ec23643_8471_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_72

@[reducible] noncomputable def ec23643_8471_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_72

@[reducible] noncomputable def ec23643_8471_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_64

@[reducible] noncomputable def ec23643_8471_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_60

@[reducible] noncomputable def ec23643_8471_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_71

@[reducible] noncomputable def ec23643_8471_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_73

@[reducible] noncomputable def ec23643_8471_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_66

@[reducible] noncomputable def ec23643_8471_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_67

@[reducible] noncomputable def ec23643_8471_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_60

@[reducible] noncomputable def ec23643_8471_1_104 :
    Nat :=
  ec23643_8471_1_91 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_106 :
    Nat :=
  ec23643_8471_1_50 ec23643_8471_1_21

@[reducible] noncomputable def ec23643_8471_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) ec23643_8471_1_68

@[reducible] noncomputable def ec23643_8471_1_108 :
    Nat :=
  ec23643_8471_1_54 ec23643_8471_1_20

@[reducible] noncomputable def ec23643_8471_1_109 :
    Nat :=
  ec23643_8471_1_82 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_111 :
    Nat :=
  ec23643_8471_1_101 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_8471_1_62

@[reducible] noncomputable def ec23643_8471_1_115 :
    Nat :=
  ec23643_8471_1_95 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_116 :
    Nat :=
  Nat.mul (nat_lit 23823644403) ec23643_8471_1_74

@[reducible] noncomputable def ec23643_8471_1_117 :
    Nat :=
  ec23643_8471_1_94 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_118 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_8471_1_65

@[reducible] noncomputable def ec23643_8471_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) ec23643_8471_1_58

@[reducible] noncomputable def ec23643_8471_1_120 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_8471_1_70

@[reducible] noncomputable def ec23643_8471_1_122 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_72 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec23643_8471_1_72

@[reducible] noncomputable def ec23643_8471_1_123 :
    Nat :=
  ec23643_8471_1_75 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_125 :
    Nat :=
  ec23643_8471_1_47 ec23643_8471_1_18

@[reducible] noncomputable def ec23643_8471_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) ec23643_8471_1_61

@[reducible] noncomputable def ec23643_8471_1_127 :
    Nat :=
  ec23643_8471_1_76 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) ec23643_8471_1_60 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 15924) ec23643_8471_1_60

@[reducible] noncomputable def ec23643_8471_1_130 :
    Nat :=
  ec23643_8471_1_84 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_131 :
    Nat :=
  ec23643_8471_1_88 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) ec23643_8471_1_56

@[reducible] noncomputable def ec23643_8471_1_133 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_8471_1_59

@[reducible] noncomputable def ec23643_8471_1_138 :
    Nat :=
  ec23643_8471_1_100 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_139 :
    Nat :=
  ec23643_8471_1_97 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_140 :
    Nat :=
  ec23643_8471_1_45 ec23643_8471_1_18

@[reducible] noncomputable def ec23643_8471_1_141 :
    Nat :=
  ec23643_8471_1_52 ec23643_8471_1_20

@[reducible] noncomputable def ec23643_8471_1_142 :
    Nat :=
  ec23643_8471_1_87 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_143 :
    Nat :=
  ec23643_8471_1_48 ec23643_8471_1_21

@[reducible] noncomputable def ec23643_8471_1_145 :
    Nat :=
  ec23643_8471_1_79 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_126

@[reducible] noncomputable def ec23643_8471_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_114

@[reducible] noncomputable def ec23643_8471_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_107

@[reducible] noncomputable def ec23643_8471_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_107

@[reducible] noncomputable def ec23643_8471_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_114

@[reducible] noncomputable def ec23643_8471_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_126

@[reducible] noncomputable def ec23643_8471_1_154 :
    Nat :=
  ec23643_8471_1_89 ec23643_8471_1_7

@[reducible] noncomputable def ec23643_8471_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294602240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294602240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294602240) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294602240))

@[reducible] noncomputable def ec23643_8471_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) ec23643_8471_1_132

@[reducible] noncomputable def ec23643_8471_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec23643_8471_1_158 :
    Nat :=
  ec23643_8471_1_82 ec23643_8471_1_7

@[reducible] noncomputable def ec23643_8471_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812))

@[reducible] noncomputable def ec23643_8471_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294582732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294582732) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294582732) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294582732))

@[reducible] noncomputable def ec23643_8471_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43200) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43200))

@[reducible] noncomputable def ec23643_8471_1_162 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_8471_1_108

@[reducible] noncomputable def ec23643_8471_1_163 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_8471_1_139

@[reducible] noncomputable def ec23643_8471_1_164 :
    Nat :=
  ec23643_8471_1_94 ec23643_8471_1_17

@[reducible] noncomputable def ec23643_8471_1_165 :
    Nat :=
  ec23643_8471_1_84 ec23643_8471_1_19

@[reducible] noncomputable def ec23643_8471_1_166 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec23643_8471_1_167 :
    Nat :=
  ec23643_8471_1_148 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_168 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_8471_1_123

@[reducible] noncomputable def ec23643_8471_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 15924) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 15924))

@[reducible] noncomputable def ec23643_8471_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) ec23643_8471_1_119

@[reducible] noncomputable def ec23643_8471_1_171 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_8471_1_131

@[reducible] noncomputable def ec23643_8471_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 246280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 246280) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 246280) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 246280))

@[reducible] noncomputable def ec23643_8471_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640))

@[reducible] noncomputable def ec23643_8471_1_174 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_8471_1_117

@[reducible] noncomputable def ec23643_8471_1_175 :
    Nat :=
  Nat.mul (nat_lit 1421) ec23643_8471_1_111

@[reducible] noncomputable def ec23643_8471_1_176 :
    Nat :=
  ec23643_8471_1_152 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_177 :
    Nat :=
  ec23643_8471_1_151 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) ec23643_8471_1_33 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec23643_8471_1_33) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) ec23643_8471_1_33 ec23643_8471_1_24

@[reducible] noncomputable def ec23643_8471_1_179 :
    Nat :=
  ec23643_8471_1_91 ec23643_8471_1_11

@[reducible] noncomputable def ec23643_8471_1_180 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_8471_1_140

@[reducible] noncomputable def ec23643_8471_1_181 :
    Nat :=
  Nat.mul (nat_lit 1421) ec23643_8471_1_104

@[reducible] noncomputable def ec23643_8471_1_182 :
    Nat :=
  ec23643_8471_1_149 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_183 :
    Nat :=
  ec23643_8471_1_101 ec23643_8471_1_11

@[reducible] noncomputable def ec23643_8471_1_184 :
    Nat :=
  Nat.mul (nat_lit 1280) ec23643_8471_1_143

@[reducible] noncomputable def ec23643_8471_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95294587852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95294587852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95294587852) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95294587852))

@[reducible] noncomputable def ec23643_8471_1_186 :
    Nat :=
  ec23643_8471_1_153 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_187 :
    Nat :=
  Nat.mul (nat_lit 23823644403) ec23643_8471_1_115

@[reducible] noncomputable def ec23643_8471_1_188 :
    Nat :=
  ec23643_8471_1_95 ec23643_8471_1_19

@[reducible] noncomputable def ec23643_8471_1_189 :
    Nat :=
  ec23643_8471_1_75 ec23643_8471_1_9

@[reducible] noncomputable def ec23643_8471_1_190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108))

@[reducible] noncomputable def ec23643_8471_1_191 :
    Nat :=
  Nat.mul (nat_lit 23823644403) ec23643_8471_1_130

@[reducible] noncomputable def ec23643_8471_1_192 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) (nat_lit 1) ec23643_8471_1_49 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 37848))

@[reducible] noncomputable def ec23643_8471_1_193 :
    Nat :=
  ec23643_8471_1_146 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_194 :
    Nat :=
  ec23643_8471_1_100 ec23643_8471_1_9

@[reducible] noncomputable def ec23643_8471_1_195 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_8471_1_142

@[reducible] noncomputable def ec23643_8471_1_196 :
    Nat :=
  ec23643_8471_1_88 ec23643_8471_1_16

@[reducible] noncomputable def ec23643_8471_1_197 :
    Nat :=
  ec23643_8471_1_79 ec23643_8471_1_17

@[reducible] noncomputable def ec23643_8471_1_198 :
    Nat :=
  ec23643_8471_1_76 ec23643_8471_1_12

@[reducible] noncomputable def ec23643_8471_1_199 :
    Nat :=
  ec23643_8471_1_87 ec23643_8471_1_16

@[reducible] noncomputable def ec23643_8471_1_200 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 23823644402)) ec23643_8471_1_133

@[reducible] noncomputable def ec23643_8471_1_201 :
    Nat :=
  ec23643_8471_1_84 ec23643_8471_1_40

@[reducible] noncomputable def ec23643_8471_1_202 :
    Nat :=
  Nat.mul (nat_lit 300) ec23643_8471_1_154

@[reducible] noncomputable def ec23643_8471_1_203 :
    Nat :=
  ec23643_8471_1_153 ec23643_8471_1_8

@[reducible] noncomputable def ec23643_8471_1_204 :
    Nat :=
  ec23643_8471_1_100 ec23643_8471_1_31

@[reducible] noncomputable def ec23643_8471_1_205 :
    Nat :=
  ec23643_8471_1_82 ec23643_8471_1_30

@[reducible] noncomputable def ec23643_8471_1_206 :
    Nat :=
  ec23643_8471_1_89 ec23643_8471_1_30

@[reducible] noncomputable def ec23643_8471_1_207 :
    Nat :=
  ec23643_8471_1_149 ec23643_8471_1_5

@[reducible] noncomputable def ec23643_8471_1_208 :
    Nat :=
  ec23643_8471_1_79 ec23643_8471_1_37

@[reducible] noncomputable def ec23643_8471_1_209 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) ec23643_8471_1_156

@[reducible] noncomputable def ec23643_8471_1_210 :
    Nat :=
  ec23643_8471_1_94 ec23643_8471_1_37

@[reducible] noncomputable def ec23643_8471_1_211 :
    Nat :=
  ec23643_8471_1_76 ec23643_8471_1_29

@[reducible] noncomputable def ec23643_8471_1_212 :
    Nat :=
  Nat.mul (nat_lit 1280) ec23643_8471_1_183

@[reducible] noncomputable def ec23643_8471_1_213 :
    Nat :=
  Nat.mul (nat_lit 406) ec23643_8471_1_164

@[reducible] noncomputable def ec23643_8471_1_214 :
    Nat :=
  Nat.mul (nat_lit 1421) ec23643_8471_1_177

@[reducible] noncomputable def ec23643_8471_1_215 :
    Nat :=
  Nat.mul (nat_lit 18612224) ec23643_8471_1_186

@[reducible] noncomputable def ec23643_8471_1_216 :
    Nat :=
  ec23643_8471_1_95 ec23643_8471_1_40

@[reducible] noncomputable def ec23643_8471_1_217 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_8471_1_199

@[reducible] noncomputable def ec23643_8471_1_218 :
    Nat :=
  ec23643_8471_1_87 ec23643_8471_1_33

@[reducible] noncomputable def ec23643_8471_1_219 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_8471_1_189

@[reducible] noncomputable def ec23643_8471_1_220 :
    Nat :=
  ec23643_8471_1_91 ec23643_8471_1_34

@[reducible] noncomputable def ec23643_8471_1_221 :
    Nat :=
  ec23643_8471_1_101 ec23643_8471_1_34

@[reducible] noncomputable def ec23643_8471_1_222 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec23643_8471_1_158

@[reducible] noncomputable def ec23643_8471_1_223 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_8471_1_176

@[reducible] noncomputable def ec23643_8471_1_224 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_8471_1_177

@[reducible] noncomputable def ec23643_8471_1_225 :
    Nat :=
  ec23643_8471_1_88 ec23643_8471_1_33

@[reducible] noncomputable def ec23643_8471_1_226 :
    Nat :=
  Nat.mul (nat_lit 200) ec23643_8471_1_167

@[reducible] noncomputable def ec23643_8471_1_227 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_8471_1_176

@[reducible] noncomputable def ec23643_8471_1_228 :
    Nat :=
  Nat.mul (nat_lit 2317) ec23643_8471_1_193

@[reducible] noncomputable def ec23643_8471_1_229 :
    Nat :=
  ec23643_8471_1_151 ec23643_8471_1_5

@[reducible] noncomputable def ec23643_8471_1_230 :
    Nat :=
  Nat.mul (nat_lit 23823644403) ec23643_8471_1_193

@[reducible] noncomputable def ec23643_8471_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) ec23643_8471_1_170

@[reducible] noncomputable def ec23643_8471_1_232 :
    Nat :=
  ec23643_8471_1_148 ec23643_8471_1_3

@[reducible] noncomputable def ec23643_8471_1_233 :
    Nat :=
  ec23643_8471_1_146 ec23643_8471_1_8

@[reducible] noncomputable def ec23643_8471_1_234 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_8471_1_197

@[reducible] noncomputable def ec23643_8471_1_235 :
    Nat :=
  ec23643_8471_1_152 ec23643_8471_1_3

@[reducible] noncomputable def ec23643_8471_1_236 :
    Nat :=
  ec23643_8471_1_97 ec23643_8471_1_29

@[reducible] noncomputable def ec23643_8471_1_237 :
    Nat :=
  ec23643_8471_1_149 ec23643_8471_1_32

@[reducible] noncomputable def ec23643_8471_1_238 :
    Nat :=
  Nat.mul (nat_lit 1280) ec23643_8471_1_220

@[reducible] noncomputable def ec23643_8471_1_239 :
    Nat :=
  ec23643_8471_1_151 ec23643_8471_1_32

@[reducible] noncomputable def ec23643_8471_1_240 :
    Nat :=
  Nat.mul (nat_lit 1280) ec23643_8471_1_203

@[reducible] noncomputable def ec23643_8471_1_241 :
    Nat :=
  ec23643_8471_1_148 ec23643_8471_1_27

@[reducible] noncomputable def ec23643_8471_1_242 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_8471_1_236

@[reducible] noncomputable def ec23643_8471_1_243 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_8471_1_218

@[reducible] noncomputable def ec23643_8471_1_244 :
    Nat :=
  Nat.mul (nat_lit 65536) ec23643_8471_1_206

@[reducible] noncomputable def ec23643_8471_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) ec23643_8471_1_209

@[reducible] noncomputable def ec23643_8471_1_246 :
    Nat :=
  ec23643_8471_1_146 ec23643_8471_1_41

@[reducible] noncomputable def ec23643_8471_1_247 :
    Nat :=
  Nat.mul (nat_lit 1280) ec23643_8471_1_216

@[reducible] noncomputable def ec23643_8471_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43200) ec23643_8471_1_231

@[reducible] noncomputable def ec23643_8471_1_249 :
    Nat :=
  ec23643_8471_1_153 ec23643_8471_1_41

@[reducible] noncomputable def ec23643_8471_1_250 :
    Nat :=
  Nat.mul (nat_lit 1280) ec23643_8471_1_207

@[reducible] noncomputable def ec23643_8471_1_251 :
    Nat :=
  Nat.add ec23643_8471_1_232 (nat_lit 0)

@[reducible] noncomputable def ec23643_8471_1_252 :
    Nat :=
  Nat.mul (nat_lit 256) ec23643_8471_1_208

@[reducible] noncomputable def ec23643_8471_1_253 :
    Nat :=
  ec23643_8471_1_152 ec23643_8471_1_27

@[reducible] noncomputable def ec23643_8471_1_254 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_248

@[reducible] noncomputable def ec23643_8471_1_256 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1551)) ec23643_8471_1_227

@[reducible] noncomputable def ec23643_8471_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_248

@[reducible] noncomputable def ec23643_8471_1_259 :
    Nat :=
  ec23643_8471_1_257 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_260 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_8471_1_241

@[reducible] noncomputable def ec23643_8471_1_261 :
    Nat :=
  ec23643_8471_1_151 ec23643_8471_1_68

@[reducible] noncomputable def ec23643_8471_1_262 :
    Nat :=
  ec23643_8471_1_153 ec23643_8471_1_61

@[reducible] noncomputable def ec23643_8471_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) ec23643_8471_1_245

@[reducible] noncomputable def ec23643_8471_1_264 :
    Nat :=
  ec23643_8471_1_146 ec23643_8471_1_61

@[reducible] noncomputable def ec23643_8471_1_265 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_8471_1_239

@[reducible] noncomputable def ec23643_8471_1_266 :
    Nat :=
  Nat.mul (nat_lit 64) ec23643_8471_1_253

@[reducible] noncomputable def ec23643_8471_1_267 :
    Nat :=
  ec23643_8471_1_149 ec23643_8471_1_68

@[reducible] noncomputable def ec23643_8471_1_268 :
    Nat :=
  ec23643_8471_1_152 ec23643_8471_1_62

@[reducible] noncomputable def ec23643_8471_1_269 :
    Nat :=
  ec23643_8471_1_254 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_272 :
    Nat :=
  ec23643_8471_1_13 ec23643_8471_1_251

@[reducible] noncomputable def ec23643_8471_1_274 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_8471_1_269

@[reducible] noncomputable def ec23643_8471_1_277 :
    Nat :=
  ec23643_8471_1_257 ec23643_8471_1_2

@[reducible] noncomputable def ec23643_8471_1_278 :
    Nat :=
  ec23643_8471_1_254 ec23643_8471_1_2

@[reducible] noncomputable def ec23643_8471_1_279 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_8471_1_269

@[reducible] noncomputable def ec23643_8471_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) ec23643_8471_1_263

@[reducible] noncomputable def ec23643_8471_1_281 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_8471_1_259

@[reducible] noncomputable def ec23643_8471_1_282 :
    Nat :=
  Nat.add ec23643_8471_1_125 ec23643_8471_1_118

@[reducible] noncomputable def ec23643_8471_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec23643_8471_1_16) :=
  ec23643_8471_1_36 ec23643_8471_1_23 ec23643_8471_1_190

@[reducible] noncomputable def ec23643_8471_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700921876) ec23643_8471_1_280

@[reducible] noncomputable def ec23643_8471_1_290 :
    Nat :=
  Nat.add ec23643_8471_1_184 ec23643_8471_1_116

@[reducible] noncomputable def ec23643_8471_1_291 :
    Nat :=
  ec23643_8471_1_257 ec23643_8471_1_39

@[reducible] noncomputable def ec23643_8471_1_294 :
    Nat :=
  ec23643_8471_1_254 ec23643_8471_1_39

@[reducible] noncomputable def ec23643_8471_1_296 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_8471_1_289

@[reducible] noncomputable def ec23643_8471_1_297 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9929)) ec23643_8471_1_279

@[reducible] noncomputable def ec23643_8471_1_298 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_8471_1_289

@[reducible] noncomputable def ec23643_8471_1_301 :
    Nat :=
  ec23643_8471_1_257 ec23643_8471_1_58

@[reducible] noncomputable def ec23643_8471_1_303 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_8471_1_291

@[reducible] noncomputable def ec23643_8471_1_304 :
    Nat :=
  ec23643_8471_1_254 ec23643_8471_1_58

@[reducible] noncomputable def ec23643_8471_1_307 :
    Nat :=
  Nat.mul (nat_lit 1) ec23643_8471_1_294

@[reducible] noncomputable def ec23643_8471_1_308 :
    Nat :=
  Nat.add ec23643_8471_1_168 ec23643_8471_1_194

@[reducible] noncomputable def ec23643_8471_1_309 :
    Nat :=
  Nat.add ec23643_8471_1_109 ec23643_8471_1_222

@[reducible] noncomputable def ec23643_8471_1_310 :
    Nat :=
  ec23643_8471_1_296 (nat_lit 1)

@[reducible] noncomputable def ec23643_8471_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_8471_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec23643_8471_1_3 ec23643_8471_1_99 ec23643_8471_1_173

@[reducible] noncomputable def ec23643_8471_1_319 :
    Nat :=
  Nat.add ec23643_8471_1_234 ec23643_8471_1_174

@[reducible] noncomputable def ec23643_8471_1_320 :
    Nat :=
  ec23643_8471_1_296 ec23643_8471_1_0

@[reducible] noncomputable def ec23643_8471_1_321 :
    Nat :=
  Nat.add ec23643_8471_1_218 ec23643_8471_1_196

@[reducible] noncomputable def ec23643_8471_1_322 :
    Nat :=
  Nat.add ec23643_8471_1_188 ec23643_8471_1_201

@[reducible] noncomputable def ec23643_8471_1_323 :
    Nat :=
  ec23643_8471_1_254 ec23643_8471_1_119

@[reducible] noncomputable def ec23643_8471_1_324 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_8471_1_301

@[reducible] noncomputable def ec23643_8471_1_325 :
    Nat :=
  Nat.add ec23643_8471_1_179 ec23643_8471_1_221

@[reducible] noncomputable def ec23643_8471_1_326 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_8471_1_304

@[reducible] noncomputable def ec23643_8471_1_327 :
    Nat :=
  ec23643_8471_1_298 ec23643_8471_1_0

@[reducible] noncomputable def ec23643_8471_1_330 :
    Nat :=
  Nat.add ec23643_8471_1_163 ec23643_8471_1_211

@[reducible] noncomputable def ec23643_8471_1_331 :
    Nat :=
  ec23643_8471_1_257 ec23643_8471_1_119

@[reducible] noncomputable def ec23643_8471_1_332 :
    Nat :=
  Nat.add ec23643_8471_1_225 ec23643_8471_1_196

@[reducible] noncomputable def ec23643_8471_1_333 :
    Nat :=
  Nat.add ec23643_8471_1_217 ec23643_8471_1_171

@[reducible] noncomputable def ec23643_8471_1_334 :
    Nat :=
  ec23643_8471_1_1 ec23643_8471_1_308

@[reducible] noncomputable def ec23643_8471_1_337 :
    Nat :=
  Nat.add ec23643_8471_1_242 ec23643_8471_1_198

@[reducible] noncomputable def ec23643_8471_1_338 :
    Nat :=
  ec23643_8471_1_296 ec23643_8471_1_28

@[reducible] noncomputable def ec23643_8471_1_339 :
    Nat :=
  ec23643_8471_1_257 ec23643_8471_1_170

@[reducible] noncomputable def ec23643_8471_1_340 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_8471_1_327

@[reducible] noncomputable def ec23643_8471_1_342 :
    Nat :=
  Nat.add ec23643_8471_1_219 ec23643_8471_1_204

@[reducible] noncomputable def ec23643_8471_1_343 :
    Nat :=
  Nat.add ec23643_8471_1_243 ec23643_8471_1_171

@[reducible] noncomputable def ec23643_8471_1_344 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec23643_8471_1_320

@[reducible] noncomputable def ec23643_8471_1_345 :
    Nat :=
  ec23643_8471_1_298 ec23643_8471_1_28

@[reducible] noncomputable def ec23643_8471_1_347 :
    Nat :=
  Nat.add ec23643_8471_1_238 ec23643_8471_1_175

@[reducible] noncomputable def ec23643_8471_1_349 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_8471_1_327

@[reducible] noncomputable def ec23643_8471_1_350 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec23643_8471_1_327

@[reducible] noncomputable def ec23643_8471_1_351 :
    Nat :=
  Nat.add ec23643_8471_1_202 ec23643_8471_1_205

@[reducible] noncomputable def ec23643_8471_1_352 :
    Nat :=
  Nat.add ec23643_8471_1_247 ec23643_8471_1_187

@[reducible] noncomputable def ec23643_8471_1_353 :
    Nat :=
  ec23643_8471_1_254 ec23643_8471_1_170

@[reducible] noncomputable def ec23643_8471_1_357 :
    Nat :=
  ec23643_8471_1_13 ec23643_8471_1_332

@[reducible] noncomputable def ec23643_8471_1_358 :
    Nat :=
  ec23643_8471_1_13 ec23643_8471_1_321

@[reducible] noncomputable def ec23643_8471_1_359 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 405)) ec23643_8471_1_319

@[reducible] noncomputable def ec23643_8471_1_361 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec23643_8471_1_330

@[reducible] noncomputable def ec23643_8471_1_362 :
    Nat :=
  ec23643_8471_1_4 ec23643_8471_1_325

@[reducible] noncomputable def ec23643_8471_1_363 :
    Nat :=
  ec23643_8471_1_4 ec23643_8471_1_322

@[reducible] noncomputable def ec23643_8471_1_365 :
    Nat :=
  ec23643_8471_1_257 ec23643_8471_1_231

@[reducible] noncomputable def ec23643_8471_1_366 :
    Nat :=
  ec23643_8471_1_254 ec23643_8471_1_231

@[reducible] noncomputable def ec23643_8471_1_367 :
    Nat :=
  ec23643_8471_1_296 ec23643_8471_1_56

@[reducible] noncomputable def ec23643_8471_1_369 :
    Nat :=
  Nat.add ec23643_8471_1_250 ec23643_8471_1_214

@[reducible] noncomputable def ec23643_8471_1_370 :
    Nat :=
  Nat.add ec23643_8471_1_252 ec23643_8471_1_213

@[reducible] noncomputable def ec23643_8471_1_371 :
    Nat :=
  ec23643_8471_1_298 ec23643_8471_1_56

@[reducible] noncomputable def ec23643_8471_1_372 :
    Nat :=
  Nat.add ec23643_8471_1_240 ec23643_8471_1_228

@[reducible] noncomputable def ec23643_8471_1_373 :
    Nat :=
  Nat.add ec23643_8471_1_215 ec23643_8471_1_246

@[reducible] noncomputable def ec23643_8471_1_374 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629173657593)) ec23643_8471_1_340

@[reducible] noncomputable def ec23643_8471_1_375 :
    Nat :=
  ec23643_8471_1_6 ec23643_8471_1_351

@[reducible] noncomputable def ec23643_8471_1_377 :
    Nat :=
  ec23643_8471_1_298 ec23643_8471_1_132

@[reducible] noncomputable def ec23643_8471_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec23643_8471_1_33) :=
  ec23643_8471_1_178 ec23643_8471_1_285

@[reducible] noncomputable def ec23643_8471_1_380 :
    Nat :=
  Nat.add ec23643_8471_1_226 ec23643_8471_1_268

@[reducible] noncomputable def ec23643_8471_1_381 :
    Nat :=
  Nat.add ec23643_8471_1_224 ec23643_8471_1_265

@[reducible] noncomputable def ec23643_8471_1_382 :
    Nat :=
  Nat.add ec23643_8471_1_260 ec23643_8471_1_223

@[reducible] noncomputable def ec23643_8471_1_383 :
    Nat :=
  ec23643_8471_1_296 ec23643_8471_1_132

@[reducible] noncomputable def ec23643_8471_1_384 :
    Nat :=
  ec23643_8471_1_4 ec23643_8471_1_373

@[reducible] noncomputable def ec23643_8471_1_385 :
    Nat :=
  ec23643_8471_1_13 ec23643_8471_1_370

@[reducible] noncomputable def ec23643_8471_1_386 :
    Nat :=
  ec23643_8471_1_13 ec23643_8471_1_369

@[reducible] noncomputable def ec23643_8471_1_388 :
    Nat :=
  ec23643_8471_1_296 ec23643_8471_1_156

@[reducible] noncomputable def ec23643_8471_1_389 :
    Nat :=
  ec23643_8471_1_298 ec23643_8471_1_156

@[reducible] noncomputable def ec23643_8471_1_390 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_8471_1_377

@[reducible] noncomputable def ec23643_8471_1_391 :
    Nat :=
  Nat.add ec23643_8471_1_267 ec23643_8471_1_237

@[reducible] noncomputable def ec23643_8471_1_392 :
    Nat :=
  Nat.add ec23643_8471_1_249 ec23643_8471_1_262

@[reducible] noncomputable def ec23643_8471_1_393 :
    Nat :=
  ec23643_8471_1_4 ec23643_8471_1_381

@[reducible] noncomputable def ec23643_8471_1_394 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec23643_8471_1_382

@[reducible] noncomputable def ec23643_8471_1_395 :
    Nat :=
  ec23643_8471_1_13 ec23643_8471_1_380

@[reducible] noncomputable def ec23643_8471_1_396 :
    Nat :=
  ec23643_8471_1_296 ec23643_8471_1_209

@[reducible] noncomputable def ec23643_8471_1_397 :
    Nat :=
  ec23643_8471_1_298 ec23643_8471_1_209

@[reducible] noncomputable def ec23643_8471_1_398 :
    Nat :=
  ec23643_8471_1_298 ec23643_8471_1_245

@[reducible] noncomputable def ec23643_8471_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) ec23643_8471_1_11) :=
  ec23643_8471_1_42 ec23643_8471_1_292 ec23643_8471_1_169

@[reducible] noncomputable def ec23643_8471_1_400 :
    Nat :=
  ec23643_8471_1_296 ec23643_8471_1_245

@[reducible] noncomputable def ec23643_8471_1_401 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec23643_8471_1_16) :=
  ec23643_8471_1_36 ec23643_8471_1_293 ec23643_8471_1_190

@[reducible] noncomputable def ec23643_8471_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec23643_8471_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec23643_8471_1_20 ec23643_8471_1_293 ec23643_8471_1_157

@[reducible] noncomputable def ec23643_8471_1_403 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) ec23643_8471_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) ec23643_8471_1_17 ec23643_8471_1_293 ec23643_8471_1_192

@[reducible] noncomputable def ec23643_8471_1_404 :
    Nat :=
  ec23643_8471_1_296 ec23643_8471_1_263

@[reducible] noncomputable def ec23643_8471_1_405 :
    Nat :=
  Nat.mul (nat_lit 65536) ec23643_8471_1_400

@[reducible] noncomputable def ec23643_8471_1_406 :
    Nat :=
  ec23643_8471_1_298 ec23643_8471_1_263

@[reducible] noncomputable def ec23643_8471_1_409 :
    Nat :=
  Nat.add ec23643_8471_1_244 ec23643_8471_1_309

@[reducible] noncomputable def ec23643_8471_1_411 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec23643_8471_1_122 ec23643_8471_1_378

@[reducible] noncomputable def ec23643_8471_1_417 :
    Nat :=
  ec23643_8471_1_298 ec23643_8471_1_280

@[reducible] noncomputable def ec23643_8471_1_418 :
    Nat :=
  ec23643_8471_1_296 ec23643_8471_1_280

@[reducible] noncomputable def ec23643_8471_1_422 :
    Nat :=
  Nat.add ec23643_8471_1_303 ec23643_8471_1_274

@[reducible] noncomputable def ec23643_8471_1_425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_8471_1_38 ec23643_8471_1_402

@[reducible] noncomputable def ec23643_8471_1_427 :
    Nat :=
  Nat.add ec23643_8471_1_324 ec23643_8471_1_278

@[reducible] noncomputable def ec23643_8471_1_430 :
    Nat :=
  Nat.add ec23643_8471_1_392 ec23643_8471_1_233

@[reducible] noncomputable def ec23643_8471_1_431 :
    Nat :=
  Nat.add ec23643_8471_1_391 ec23643_8471_1_229

@[reducible] noncomputable def ec23643_8471_1_432 :
    Nat :=
  ec23643_8471_1_10 ec23643_8471_1_427

@[reducible] noncomputable def ec23643_8471_1_433 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) ec23643_8471_1_33) :=
  ec23643_8471_1_178 ec23643_8471_1_401

@[reducible] noncomputable def ec23643_8471_1_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 15924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 15924) ec23643_8471_1_34) :=
  ec23643_8471_1_63 ec23643_8471_1_22 ec23643_8471_1_399

@[reducible] noncomputable def ec23643_8471_1_435 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 37848) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 37848) ec23643_8471_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 37848) ec23643_8471_1_37 ec23643_8471_1_22 ec23643_8471_1_403

@[reducible] noncomputable def ec23643_8471_1_436 :
    Nat :=
  Nat.add ec23643_8471_1_281 ec23643_8471_1_366

@[reducible] noncomputable def ec23643_8471_1_440 :
    Nat :=
  Nat.add ec23643_8471_1_323 ec23643_8471_1_307

@[reducible] noncomputable def ec23643_8471_1_444 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec23643_8471_1_431

@[reducible] noncomputable def ec23643_8471_1_445 :
    Nat :=
  ec23643_8471_1_4 ec23643_8471_1_430

@[reducible] noncomputable def ec23643_8471_1_446 :
    Nat :=
  Nat.add ec23643_8471_1_339 ec23643_8471_1_304

@[reducible] noncomputable def ec23643_8471_1_447 :
    Nat :=
  Nat.add ec23643_8471_1_331 ec23643_8471_1_326

@[reducible] noncomputable def ec23643_8471_1_448 :
    Nat :=
  Nat.add ec23643_8471_1_395 ec23643_8471_1_256

@[reducible] noncomputable def ec23643_8471_1_450 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) ec23643_8471_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) ec23643_8471_1_27 ec23643_8471_1_293 ec23643_8471_1_316

@[reducible] noncomputable def ec23643_8471_1_451 :
    Nat :=
  ec23643_8471_1_10 ec23643_8471_1_436

@[reducible] noncomputable def ec23643_8471_1_453 :
    Nat :=
  Nat.add ec23643_8471_1_272 ec23643_8471_1_394

@[reducible] noncomputable def ec23643_8471_1_454 :
    Nat :=
  ec23643_8471_1_10 ec23643_8471_1_446

@[reducible] noncomputable def ec23643_8471_1_455 :
    Nat :=
  ec23643_8471_1_10 ec23643_8471_1_447

@[reducible] noncomputable def ec23643_8471_1_456 :
    Nat :=
  Nat.add ec23643_8471_1_344 ec23643_8471_1_338

@[reducible] noncomputable def ec23643_8471_1_458 :
    Nat :=
  Nat.add ec23643_8471_1_347 ec23643_8471_1_362

@[reducible] noncomputable def ec23643_8471_1_461 :
    Nat :=
  Nat.add ec23643_8471_1_371 ec23643_8471_1_345

@[reducible] noncomputable def ec23643_8471_1_465 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec23643_8471_1_128 ec23643_8471_1_434

@[reducible] noncomputable def ec23643_8471_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec23643_8471_1_122 ec23643_8471_1_433

@[reducible] noncomputable def ec23643_8471_1_473 :
    Nat :=
  Nat.add ec23643_8471_1_365 ec23643_8471_1_353

@[reducible] noncomputable def ec23643_8471_1_475 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 37848) ec23643_8471_1_71 ec23643_8471_1_435

@[reducible] noncomputable def ec23643_8471_1_483 :
    Nat :=
  ec23643_8471_1_6 ec23643_8471_1_456

@[reducible] noncomputable def ec23643_8471_1_488 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131071)) ec23643_8471_1_461

@[reducible] noncomputable def ec23643_8471_1_489 :
    Nat :=
  ec23643_8471_1_10 ec23643_8471_1_473

@[reducible] noncomputable def ec23643_8471_1_490 :
    Nat :=
  Nat.add ec23643_8471_1_388 ec23643_8471_1_349

@[reducible] noncomputable def ec23643_8471_1_492 :
    Nat :=
  Nat.add ec23643_8471_1_310 ec23643_8471_1_406

@[reducible] noncomputable def ec23643_8471_1_493 :
    Nat :=
  Nat.add ec23643_8471_1_397 ec23643_8471_1_350

@[reducible] noncomputable def ec23643_8471_1_494 :
    Nat :=
  ec23643_8471_1_1 ec23643_8471_1_490

@[reducible] noncomputable def ec23643_8471_1_504 :
    Nat :=
  Nat.add ec23643_8471_1_383 ec23643_8471_1_389

@[reducible] noncomputable def ec23643_8471_1_506 :
    Nat :=
  ec23643_8471_1_6 ec23643_8471_1_492

@[reducible] noncomputable def ec23643_8471_1_509 :
    Nat :=
  ec23643_8471_1_1 ec23643_8471_1_504

@[reducible] noncomputable def ec23643_8471_1_510 :
    Nat :=
  Nat.add ec23643_8471_1_277 ec23643_8471_1_440

@[reducible] noncomputable def ec23643_8471_1_511 :
    Nat :=
  Nat.add ec23643_8471_1_396 ec23643_8471_1_390

@[reducible] noncomputable def ec23643_8471_1_513 :
    Nat :=
  Nat.add ec23643_8471_1_338 ec23643_8471_1_417

@[reducible] noncomputable def ec23643_8471_1_515 :
    Nat :=
  ec23643_8471_1_10 ec23643_8471_1_510

@[reducible] noncomputable def ec23643_8471_1_516 :
    Nat :=
  ec23643_8471_1_6 ec23643_8471_1_513

@[reducible] noncomputable def ec23643_8471_1_519 :
    Nat :=
  Nat.add ec23643_8471_1_454 ec23643_8471_1_297

@[reducible] noncomputable def ec23643_8471_1_525 :
    Nat :=
  Nat.add ec23643_8471_1_372 ec23643_8471_1_445

@[reducible] noncomputable def ec23643_8471_1_527 :
    Nat :=
  Nat.add ec23643_8471_1_404 ec23643_8471_1_418

@[reducible] noncomputable def ec23643_8471_1_529 :
    Nat :=
  Nat.add ec23643_8471_1_386 ec23643_8471_1_444

@[reducible] noncomputable def ec23643_8471_1_546 :
    Nat :=
  Nat.add ec23643_8471_1_509 ec23643_8471_1_374

@[reducible] noncomputable def ec23643_8471_1_553 :
    Nat :=
  Nat.add ec23643_8471_1_451 ec23643_8471_1_432

@[reducible] noncomputable def ec23643_8471_1_559 :
    Nat :=
  Nat.add ec23643_8471_1_405 ec23643_8471_1_493

@[reducible] noncomputable def ec23643_8471_1_560 :
    Nat :=
  Nat.add ec23643_8471_1_422 ec23643_8471_1_489

@[reducible] noncomputable def ec23643_8471_1_569 :
    Nat :=
  Nat.add ec23643_8471_1_527 ec23643_8471_1_398

@[reducible] noncomputable def ec23643_8471_1_571 :
    Nat :=
  ec23643_8471_1_6 ec23643_8471_1_569

@[reducible] noncomputable def ec23643_8471_1_573 :
    Nat :=
  Nat.add ec23643_8471_1_455 ec23643_8471_1_515

@[reducible] noncomputable def ec23643_8471_1_574 :
    Nat :=
  Nat.add ec23643_8471_1_494 ec23643_8471_1_506

@[reducible] noncomputable def ec23643_8471_1_576 :
    Nat :=
  Nat.add ec23643_8471_1_516 ec23643_8471_1_488

@[reducible] noncomputable def ec23643_8471_1_604 :
    Nat :=
  Nat.add ec23643_8471_1_559 ec23643_8471_1_483

@[reducible] noncomputable def ec23643_8471_1_610 :
    Nat :=
  Nat.add ec23643_8471_1_519 ec23643_8471_1_560

@[reducible] noncomputable def ec23643_8471_1_625 :
    Nat :=
  Nat.add ec23643_8471_1_511 ec23643_8471_1_574

@[reducible] noncomputable def ec23643_8471_1_641 :
    Nat :=
  Nat.add ec23643_8471_1_553 ec23643_8471_1_573

@[reducible] noncomputable def ec23643_8471_1_650 :
    Nat :=
  Nat.add ec23643_8471_1_571 ec23643_8471_1_604

@[reducible] noncomputable def ec23643_8471_1_653 :
    Nat :=
  Nat.add ec23643_8471_1_546 ec23643_8471_1_625

@[reducible] noncomputable def ec23643_8471_1_660 :
    Nat :=
  Nat.add ec23643_8471_1_576 ec23643_8471_1_650

/-! ## The mobile obstruction -/

@[reducible] noncomputable def ec23643_11235_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448900) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) ec23643_11235_1_1

@[reducible] noncomputable def ec23643_11235_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) ec23643_11235_1_18

@[reducible] noncomputable def ec23643_11235_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_7

@[reducible] noncomputable def ec23643_11235_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_11235_1_16

@[reducible] noncomputable def ec23643_11235_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) ec23643_11235_1_4

@[reducible] noncomputable def ec23643_11235_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_12

@[reducible] noncomputable def ec23643_11235_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec23643_11235_1_20

@[reducible] noncomputable def ec23643_11235_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) ec23643_11235_1_15

@[reducible] noncomputable def ec23643_11235_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec23643_11235_1_9

@[reducible] noncomputable def ec23643_11235_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) ec23643_11235_1_5

@[reducible] noncomputable def ec23643_11235_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) ec23643_11235_1_11

@[reducible] noncomputable def ec23643_11235_1_44 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_11235_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec23643_11235_1_26

@[reducible] noncomputable def ec23643_11235_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448900) ec23643_11235_1_13

@[reducible] noncomputable def ec23643_11235_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_11235_1_26

@[reducible] noncomputable def ec23643_11235_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec23643_11235_1_25

@[reducible] noncomputable def ec23643_11235_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec23643_11235_1_8

@[reducible] noncomputable def ec23643_11235_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec23643_11235_1_19

@[reducible] noncomputable def ec23643_11235_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) ec23643_11235_1_6

@[reducible] noncomputable def ec23643_11235_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_40

@[reducible] noncomputable def ec23643_11235_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_45

@[reducible] noncomputable def ec23643_11235_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_40

@[reducible] noncomputable def ec23643_11235_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_41

@[reducible] noncomputable def ec23643_11235_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_47

@[reducible] noncomputable def ec23643_11235_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_45

@[reducible] noncomputable def ec23643_11235_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_47

@[reducible] noncomputable def ec23643_11235_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_41

@[reducible] noncomputable def ec23643_11235_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) ec23643_11235_1_51

@[reducible] noncomputable def ec23643_11235_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) ec23643_11235_1_49

@[reducible] noncomputable def ec23643_11235_1_68 :
    Nat :=
  ec23643_11235_1_53 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_69 :
    Nat :=
  ec23643_11235_1_65 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_70 :
    Nat :=
  ec23643_11235_1_62 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) ec23643_11235_1_33

@[reducible] noncomputable def ec23643_11235_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) ec23643_11235_1_36

@[reducible] noncomputable def ec23643_11235_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) ec23643_11235_1_50

@[reducible] noncomputable def ec23643_11235_1_74 :
    Nat :=
  ec23643_11235_1_58 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_11235_1_46

@[reducible] noncomputable def ec23643_11235_1_77 :
    Nat :=
  ec23643_11235_1_64 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) ec23643_11235_1_42

@[reducible] noncomputable def ec23643_11235_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec23643_11235_1_38

@[reducible] noncomputable def ec23643_11235_1_80 :
    Nat :=
  ec23643_11235_1_55 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_81 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_11235_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec23643_11235_1_46

@[reducible] noncomputable def ec23643_11235_1_82 :
    Nat :=
  ec23643_11235_1_60 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_37

@[reducible] noncomputable def ec23643_11235_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) ec23643_11235_1_39

@[reducible] noncomputable def ec23643_11235_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) ec23643_11235_1_31

@[reducible] noncomputable def ec23643_11235_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_34

@[reducible] noncomputable def ec23643_11235_1_88 :
    Nat :=
  ec23643_11235_1_59 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_11235_1_35

@[reducible] noncomputable def ec23643_11235_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_73

@[reducible] noncomputable def ec23643_11235_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_75

@[reducible] noncomputable def ec23643_11235_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_71

@[reducible] noncomputable def ec23643_11235_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_72

@[reducible] noncomputable def ec23643_11235_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_73

@[reducible] noncomputable def ec23643_11235_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_75

@[reducible] noncomputable def ec23643_11235_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_71

@[reducible] noncomputable def ec23643_11235_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_72

@[reducible] noncomputable def ec23643_11235_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_67

@[reducible] noncomputable def ec23643_11235_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_67

@[reducible] noncomputable def ec23643_11235_1_113 :
    Nat :=
  ec23643_11235_1_96 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) ec23643_11235_1_66

@[reducible] noncomputable def ec23643_11235_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_11235_1_89

@[reducible] noncomputable def ec23643_11235_1_117 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_88

@[reducible] noncomputable def ec23643_11235_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_84

@[reducible] noncomputable def ec23643_11235_1_119 :
    Nat :=
  ec23643_11235_1_64 ec23643_11235_1_25

@[reducible] noncomputable def ec23643_11235_1_120 :
    Nat :=
  ec23643_11235_1_62 ec23643_11235_1_13

@[reducible] noncomputable def ec23643_11235_1_121 :
    Nat :=
  ec23643_11235_1_94 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec23643_11235_1_79

@[reducible] noncomputable def ec23643_11235_1_125 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_80

@[reducible] noncomputable def ec23643_11235_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75

@[reducible] noncomputable def ec23643_11235_1_127 :
    Nat :=
  ec23643_11235_1_109 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_128 :
    Nat :=
  ec23643_11235_1_58 ec23643_11235_1_9

@[reducible] noncomputable def ec23643_11235_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) ec23643_11235_1_85

@[reducible] noncomputable def ec23643_11235_1_131 :
    Nat :=
  ec23643_11235_1_55 ec23643_11235_1_13

@[reducible] noncomputable def ec23643_11235_1_132 :
    Nat :=
  ec23643_11235_1_105 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_133 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551615) ec23643_11235_1_69

@[reducible] noncomputable def ec23643_11235_1_134 :
    Nat :=
  ec23643_11235_1_100 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_135 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_11235_1_82

@[reducible] noncomputable def ec23643_11235_1_137 :
    Nat :=
  ec23643_11235_1_103 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) ec23643_11235_1_86

@[reducible] noncomputable def ec23643_11235_1_140 :
    Nat :=
  ec23643_11235_1_93 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_141 :
    Nat :=
  Nat.mul (nat_lit 18612224) ec23643_11235_1_70

@[reducible] noncomputable def ec23643_11235_1_142 :
    Nat :=
  ec23643_11235_1_91 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_143 :
    Nat :=
  ec23643_11235_1_107 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_144 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_74

@[reducible] noncomputable def ec23643_11235_1_145 :
    Nat :=
  ec23643_11235_1_59 ec23643_11235_1_5

@[reducible] noncomputable def ec23643_11235_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_87

@[reducible] noncomputable def ec23643_11235_1_147 :
    Nat :=
  ec23643_11235_1_60 ec23643_11235_1_25

@[reducible] noncomputable def ec23643_11235_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) ec23643_11235_1_78

@[reducible] noncomputable def ec23643_11235_1_149 :
    Nat :=
  ec23643_11235_1_97 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_139

@[reducible] noncomputable def ec23643_11235_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_123

@[reducible] noncomputable def ec23643_11235_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_123

@[reducible] noncomputable def ec23643_11235_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_129

@[reducible] noncomputable def ec23643_11235_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_148

@[reducible] noncomputable def ec23643_11235_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_129

@[reducible] noncomputable def ec23643_11235_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_115

@[reducible] noncomputable def ec23643_11235_1_160 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_139

@[reducible] noncomputable def ec23643_11235_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_115

@[reducible] noncomputable def ec23643_11235_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_148

@[reducible] noncomputable def ec23643_11235_1_163 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_11235_1_119

@[reducible] noncomputable def ec23643_11235_1_164 :
    Nat :=
  ec23643_11235_1_91 ec23643_11235_1_19

@[reducible] noncomputable def ec23643_11235_1_165 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 744491600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 744491600) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 744491600))

@[reducible] noncomputable def ec23643_11235_1_166 :
    Nat :=
  ec23643_11235_1_100 ec23643_11235_1_26

@[reducible] noncomputable def ec23643_11235_1_167 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec23643_11235_1_145

@[reducible] noncomputable def ec23643_11235_1_168 :
    Nat :=
  ec23643_11235_1_161 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700135440))

@[reducible] noncomputable def ec23643_11235_1_170 :
    Nat :=
  ec23643_11235_1_162 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_146

@[reducible] noncomputable def ec23643_11235_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec23643_11235_1_173 :
    Nat :=
  ec23643_11235_1_105 ec23643_11235_1_4

@[reducible] noncomputable def ec23643_11235_1_174 :
    Nat :=
  Nat.mul (nat_lit 18612224) ec23643_11235_1_137

@[reducible] noncomputable def ec23643_11235_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216))

@[reducible] noncomputable def ec23643_11235_1_176 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78905348))

@[reducible] noncomputable def ec23643_11235_1_177 :
    Nat :=
  ec23643_11235_1_158 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_178 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_11235_1_143

@[reducible] noncomputable def ec23643_11235_1_179 :
    Nat :=
  Nat.mul (nat_lit 18612224) ec23643_11235_1_121

@[reducible] noncomputable def ec23643_11235_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec23643_11235_1_181 :
    Nat :=
  ec23643_11235_1_155 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_182 :
    Nat :=
  ec23643_11235_1_151 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640))

@[reducible] noncomputable def ec23643_11235_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448900) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448900))

@[reducible] noncomputable def ec23643_11235_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_118

@[reducible] noncomputable def ec23643_11235_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448904) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448904) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448904))

@[reducible] noncomputable def ec23643_11235_1_188 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_11235_1_149

@[reducible] noncomputable def ec23643_11235_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47600) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47600))

@[reducible] noncomputable def ec23643_11235_1_190 :
    Nat :=
  ec23643_11235_1_153 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_191 :
    Nat :=
  ec23643_11235_1_93 ec23643_11235_1_26

@[reducible] noncomputable def ec23643_11235_1_192 :
    Nat :=
  Nat.mul (nat_lit 300) ec23643_11235_1_113

@[reducible] noncomputable def ec23643_11235_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812))

@[reducible] noncomputable def ec23643_11235_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8400) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8400))

@[reducible] noncomputable def ec23643_11235_1_195 :
    Nat :=
  ec23643_11235_1_94 ec23643_11235_1_18

@[reducible] noncomputable def ec23643_11235_1_196 :
    Nat :=
  ec23643_11235_1_156 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_197 :
    Nat :=
  ec23643_11235_1_152 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 963362762505407623646517600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 963362762505407623646517600) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 963362762505407623646517600))

@[reducible] noncomputable def ec23643_11235_1_199 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec23643_11235_1_132

@[reducible] noncomputable def ec23643_11235_1_200 :
    Nat :=
  ec23643_11235_1_160 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_201 :
    Nat :=
  ec23643_11235_1_109 ec23643_11235_1_8

@[reducible] noncomputable def ec23643_11235_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) ec23643_11235_1_114

@[reducible] noncomputable def ec23643_11235_1_203 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_128

@[reducible] noncomputable def ec23643_11235_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640))

@[reducible] noncomputable def ec23643_11235_1_206 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_134

@[reducible] noncomputable def ec23643_11235_1_207 :
    Nat :=
  ec23643_11235_1_97 ec23643_11235_1_19

@[reducible] noncomputable def ec23643_11235_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412924))

@[reducible] noncomputable def ec23643_11235_1_209 :
    Nat :=
  ec23643_11235_1_157 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_210 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551614)) ec23643_11235_1_117

@[reducible] noncomputable def ec23643_11235_1_212 :
    Nat → Nat :=
  Nat.add ec23643_11235_1_191

@[reducible] noncomputable def ec23643_11235_1_213 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18612223)) ec23643_11235_1_125

@[reducible] noncomputable def ec23643_11235_1_214 :
    Nat :=
  ec23643_11235_1_93 ec23643_11235_1_46

@[reducible] noncomputable def ec23643_11235_1_215 :
    Nat :=
  ec23643_11235_1_105 ec23643_11235_1_36

@[reducible] noncomputable def ec23643_11235_1_216 :
    Nat :=
  ec23643_11235_1_100 ec23643_11235_1_46

@[reducible] noncomputable def ec23643_11235_1_217 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_11235_1_207

@[reducible] noncomputable def ec23643_11235_1_218 :
    Nat :=
  ec23643_11235_1_160 ec23643_11235_1_1

@[reducible] noncomputable def ec23643_11235_1_219 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_11235_1_190

@[reducible] noncomputable def ec23643_11235_1_220 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_11235_1_209

@[reducible] noncomputable def ec23643_11235_1_221 :
    Nat :=
  ec23643_11235_1_109 ec23643_11235_1_49

@[reducible] noncomputable def ec23643_11235_1_222 :
    Nat :=
  ec23643_11235_1_94 ec23643_11235_1_33

@[reducible] noncomputable def ec23643_11235_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) ec23643_11235_1_202

@[reducible] noncomputable def ec23643_11235_1_224 :
    Nat :=
  ec23643_11235_1_91 ec23643_11235_1_50

@[reducible] noncomputable def ec23643_11235_1_225 :
    Nat :=
  ec23643_11235_1_107 ec23643_11235_1_49

@[reducible] noncomputable def ec23643_11235_1_226 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_11235_1_197

@[reducible] noncomputable def ec23643_11235_1_227 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_11235_1_196

@[reducible] noncomputable def ec23643_11235_1_228 :
    Nat :=
  Nat.mul (nat_lit 18612224) ec23643_11235_1_170

@[reducible] noncomputable def ec23643_11235_1_229 :
    Nat :=
  Nat.mul (nat_lit 300) ec23643_11235_1_177

@[reducible] noncomputable def ec23643_11235_1_230 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec23643_11235_1_182

@[reducible] noncomputable def ec23643_11235_1_231 :
    Nat :=
  ec23643_11235_1_96 ec23643_11235_1_36

@[reducible] noncomputable def ec23643_11235_1_232 :
    Nat :=
  ec23643_11235_1_103 ec23643_11235_1_33

@[reducible] noncomputable def ec23643_11235_1_233 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_196

@[reducible] noncomputable def ec23643_11235_1_234 :
    Nat :=
  ec23643_11235_1_161 ec23643_11235_1_16

@[reducible] noncomputable def ec23643_11235_1_235 :
    Nat :=
  Nat.mul (nat_lit 7) ec23643_11235_1_168

@[reducible] noncomputable def ec23643_11235_1_236 :
    Nat :=
  ec23643_11235_1_153 ec23643_11235_1_20

@[reducible] noncomputable def ec23643_11235_1_237 :
    Nat :=
  ec23643_11235_1_158 ec23643_11235_1_16

@[reducible] noncomputable def ec23643_11235_1_238 :
    Nat :=
  ec23643_11235_1_156 ec23643_11235_1_11

@[reducible] noncomputable def ec23643_11235_1_239 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_209

@[reducible] noncomputable def ec23643_11235_1_240 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_11235_1_209

@[reducible] noncomputable def ec23643_11235_1_241 :
    Nat :=
  ec23643_11235_1_151 ec23643_11235_1_1

@[reducible] noncomputable def ec23643_11235_1_242 :
    Nat :=
  ec23643_11235_1_157 ec23643_11235_1_15

@[reducible] noncomputable def ec23643_11235_1_243 :
    Nat :=
  Nat.mul (nat_lit 200) ec23643_11235_1_181

@[reducible] noncomputable def ec23643_11235_1_244 :
    Nat :=
  ec23643_11235_1_152 ec23643_11235_1_20

@[reducible] noncomputable def ec23643_11235_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_171

@[reducible] noncomputable def ec23643_11235_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_186

@[reducible] noncomputable def ec23643_11235_1_247 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_168

@[reducible] noncomputable def ec23643_11235_1_248 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_197

@[reducible] noncomputable def ec23643_11235_1_249 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_166

@[reducible] noncomputable def ec23643_11235_1_250 :
    Nat :=
  ec23643_11235_1_155 ec23643_11235_1_15

@[reducible] noncomputable def ec23643_11235_1_251 :
    Nat :=
  ec23643_11235_1_158 ec23643_11235_1_35

@[reducible] noncomputable def ec23643_11235_1_252 :
    Nat :=
  Nat.mul (nat_lit 65536) ec23643_11235_1_231

@[reducible] noncomputable def ec23643_11235_1_253 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_11235_1_225

@[reducible] noncomputable def ec23643_11235_1_254 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_246

@[reducible] noncomputable def ec23643_11235_1_255 :
    Nat :=
  ec23643_11235_1_152 ec23643_11235_1_38

@[reducible] noncomputable def ec23643_11235_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_245

@[reducible] noncomputable def ec23643_11235_1_257 :
    Nat :=
  Nat.add ec23643_11235_1_236 (nat_lit 0)

@[reducible] noncomputable def ec23643_11235_1_258 :
    Nat :=
  ec23643_11235_1_162 ec23643_11235_1_42

@[reducible] noncomputable def ec23643_11235_1_259 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_11235_1_250

@[reducible] noncomputable def ec23643_11235_1_260 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_238

@[reducible] noncomputable def ec23643_11235_1_261 :
    Nat :=
  ec23643_11235_1_151 ec23643_11235_1_31

@[reducible] noncomputable def ec23643_11235_1_262 :
    Nat :=
  ec23643_11235_1_153 ec23643_11235_1_38

@[reducible] noncomputable def ec23643_11235_1_263 :
    Nat :=
  Nat.mul (nat_lit 8) ec23643_11235_1_242

@[reducible] noncomputable def ec23643_11235_1_264 :
    Nat :=
  ec23643_11235_1_157 ec23643_11235_1_39

@[reducible] noncomputable def ec23643_11235_1_265 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_216

@[reducible] noncomputable def ec23643_11235_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) ec23643_11235_1_223

@[reducible] noncomputable def ec23643_11235_1_267 :
    Nat :=
  ec23643_11235_1_160 ec23643_11235_1_31

@[reducible] noncomputable def ec23643_11235_1_268 :
    Nat :=
  ec23643_11235_1_156 ec23643_11235_1_42

@[reducible] noncomputable def ec23643_11235_1_269 :
    Nat :=
  Nat.add ec23643_11235_1_237 (nat_lit 0)

@[reducible] noncomputable def ec23643_11235_1_270 :
    Nat :=
  ec23643_11235_1_161 ec23643_11235_1_35

@[reducible] noncomputable def ec23643_11235_1_271 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2551)) ec23643_11235_1_247

@[reducible] noncomputable def ec23643_11235_1_272 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 551)) ec23643_11235_1_248

@[reducible] noncomputable def ec23643_11235_1_273 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 943)) ec23643_11235_1_239

@[reducible] noncomputable def ec23643_11235_1_274 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 186121791)) ec23643_11235_1_233

@[reducible] noncomputable def ec23643_11235_1_277 :
    Nat :=
  ec23643_11235_1_156 ec23643_11235_1_78

@[reducible] noncomputable def ec23643_11235_1_278 :
    Nat :=
  ec23643_11235_1_160 ec23643_11235_1_86

@[reducible] noncomputable def ec23643_11235_1_279 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_11235_1_258

@[reducible] noncomputable def ec23643_11235_1_280 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_11235_1_251

@[reducible] noncomputable def ec23643_11235_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_256

@[reducible] noncomputable def ec23643_11235_1_282 :
    Nat :=
  ec23643_11235_1_157 ec23643_11235_1_85

@[reducible] noncomputable def ec23643_11235_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) ec23643_11235_1_266

@[reducible] noncomputable def ec23643_11235_1_284 :
    Nat :=
  Nat.mul (nat_lit 64) ec23643_11235_1_255

@[reducible] noncomputable def ec23643_11235_1_285 :
    Nat :=
  Nat.mul (nat_lit 64) ec23643_11235_1_268

@[reducible] noncomputable def ec23643_11235_1_286 :
    Nat :=
  Nat.mul (nat_lit 10) ec23643_11235_1_262

@[reducible] noncomputable def ec23643_11235_1_287 :
    Nat :=
  ec23643_11235_1_162 ec23643_11235_1_78

@[reducible] noncomputable def ec23643_11235_1_288 :
    Nat :=
  ec23643_11235_1_161 ec23643_11235_1_89

@[reducible] noncomputable def ec23643_11235_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_254

@[reducible] noncomputable def ec23643_11235_1_290 :
    Nat :=
  Nat.mul (nat_lit 64) ec23643_11235_1_270

@[reducible] noncomputable def ec23643_11235_1_292 :
    Nat :=
  ec23643_11235_1_152 ec23643_11235_1_79

@[reducible] noncomputable def ec23643_11235_1_293 :
    Nat :=
  ec23643_11235_1_155 ec23643_11235_1_85

@[reducible] noncomputable def ec23643_11235_1_294 :
    Nat :=
  ec23643_11235_1_151 ec23643_11235_1_86

@[reducible] noncomputable def ec23643_11235_1_297 :
    Nat :=
  ec23643_11235_1_17 ec23643_11235_1_257

@[reducible] noncomputable def ec23643_11235_1_298 :
    Nat :=
  ec23643_11235_1_17 ec23643_11235_1_260

@[reducible] noncomputable def ec23643_11235_1_299 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_283

@[reducible] noncomputable def ec23643_11235_1_300 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_283

@[reducible] noncomputable def ec23643_11235_1_303 :
    Nat :=
  ec23643_11235_1_17 ec23643_11235_1_269

@[reducible] noncomputable def ec23643_11235_1_304 :
    Nat :=
  ec23643_11235_1_300 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_305 :
    Nat :=
  Nat.add ec23643_11235_1_68 ec23643_11235_1_203

@[reducible] noncomputable def ec23643_11235_1_307 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_289

@[reducible] noncomputable def ec23643_11235_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_281

@[reducible] noncomputable def ec23643_11235_1_310 :
    Nat :=
  ec23643_11235_1_299 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_311 :
    Nat :=
  Nat.add ec23643_11235_1_120 ec23643_11235_1_141

@[reducible] noncomputable def ec23643_11235_1_313 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_11235_1_26) :=
  fun (d : Nat) ↦ ec23643_11235_1_44 (ec23643_11235_1_29 d) ec23643_11235_1_180

@[reducible] noncomputable def ec23643_11235_1_315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47600) ec23643_11235_1_7 ec23643_11235_1_28 ec23643_11235_1_189

@[reducible] noncomputable def ec23643_11235_1_319 :
    Nat :=
  Nat.add ec23643_11235_1_133 ec23643_11235_1_167

@[reducible] noncomputable def ec23643_11235_1_320 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_310

@[reducible] noncomputable def ec23643_11235_1_321 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec23643_11235_1_304

@[reducible] noncomputable def ec23643_11235_1_322 :
    Nat :=
  ec23643_11235_1_300 ec23643_11235_1_6

@[reducible] noncomputable def ec23643_11235_1_323 :
    Nat :=
  ec23643_11235_1_212 ec23643_11235_1_140

@[reducible] noncomputable def ec23643_11235_1_324 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec23643_11235_1_310

@[reducible] noncomputable def ec23643_11235_1_325 :
    Nat :=
  Nat.add ec23643_11235_1_140 ec23643_11235_1_166

@[reducible] noncomputable def ec23643_11235_1_326 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_307

@[reducible] noncomputable def ec23643_11235_1_327 :
    Nat :=
  ec23643_11235_1_299 ec23643_11235_1_6

@[reducible] noncomputable def ec23643_11235_1_328 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_309

@[reducible] noncomputable def ec23643_11235_1_331 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_328

@[reducible] noncomputable def ec23643_11235_1_332 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_328

@[reducible] noncomputable def ec23643_11235_1_333 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_326

@[reducible] noncomputable def ec23643_11235_1_334 :
    Nat :=
  Nat.add ec23643_11235_1_188 ec23643_11235_1_164

@[reducible] noncomputable def ec23643_11235_1_335 :
    Nat :=
  ec23643_11235_1_331 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_337 :
    Nat :=
  Nat.add ec23643_11235_1_173 ec23643_11235_1_199

@[reducible] noncomputable def ec23643_11235_1_338 :
    Nat :=
  ec23643_11235_1_332 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_340 :
    Nat :=
  ec23643_11235_1_299 ec23643_11235_1_51

@[reducible] noncomputable def ec23643_11235_1_341 :
    Nat :=
  ec23643_11235_1_300 ec23643_11235_1_51

@[reducible] noncomputable def ec23643_11235_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 744491600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) ec23643_11235_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 744491600) ec23643_11235_1_11 ec23643_11235_1_101 ec23643_11235_1_165

@[reducible] noncomputable def ec23643_11235_1_348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec23643_11235_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec23643_11235_1_20 ec23643_11235_1_101 ec23643_11235_1_204

@[reducible] noncomputable def ec23643_11235_1_349 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_11235_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec23643_11235_1_16 ec23643_11235_1_101 ec23643_11235_1_183

@[reducible] noncomputable def ec23643_11235_1_350 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1208925819614629173657597)) ec23643_11235_1_320

@[reducible] noncomputable def ec23643_11235_1_353 :
    Nat :=
  ec23643_11235_1_299 ec23643_11235_1_66

@[reducible] noncomputable def ec23643_11235_1_355 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_335

@[reducible] noncomputable def ec23643_11235_1_356 :
    Nat :=
  Nat.add ec23643_11235_1_192 ec23643_11235_1_215

@[reducible] noncomputable def ec23643_11235_1_358 :
    Nat :=
  ec23643_11235_1_332 ec23643_11235_1_7

@[reducible] noncomputable def ec23643_11235_1_359 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_11235_1_338

@[reducible] noncomputable def ec23643_11235_1_360 :
    Nat :=
  Nat.add ec23643_11235_1_179 ec23643_11235_1_232

@[reducible] noncomputable def ec23643_11235_1_361 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_11235_1_335

@[reducible] noncomputable def ec23643_11235_1_363 :
    Nat :=
  Nat.add ec23643_11235_1_178 ec23643_11235_1_221

@[reducible] noncomputable def ec23643_11235_1_364 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_340

@[reducible] noncomputable def ec23643_11235_1_365 :
    Nat :=
  ec23643_11235_1_331 ec23643_11235_1_7

@[reducible] noncomputable def ec23643_11235_1_366 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) ec23643_11235_1_333

@[reducible] noncomputable def ec23643_11235_1_367 :
    Nat :=
  Nat.add ec23643_11235_1_195 ec23643_11235_1_222

@[reducible] noncomputable def ec23643_11235_1_368 :
    Nat :=
  ec23643_11235_1_300 ec23643_11235_1_66

@[reducible] noncomputable def ec23643_11235_1_370 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_366

@[reducible] noncomputable def ec23643_11235_1_371 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec23643_11235_1_334

@[reducible] noncomputable def ec23643_11235_1_372 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_366

@[reducible] noncomputable def ec23643_11235_1_373 :
    Nat :=
  Nat.add ec23643_11235_1_217 ec23643_11235_1_224

@[reducible] noncomputable def ec23643_11235_1_374 :
    Nat :=
  Nat.add ec23643_11235_1_253 ec23643_11235_1_201

@[reducible] noncomputable def ec23643_11235_1_375 :
    Nat :=
  ec23643_11235_1_299 ec23643_11235_1_114

@[reducible] noncomputable def ec23643_11235_1_376 :
    Nat :=
  ec23643_11235_1_370 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_377 :
    Nat :=
  ec23643_11235_1_300 ec23643_11235_1_114

@[reducible] noncomputable def ec23643_11235_1_378 :
    Nat :=
  ec23643_11235_1_332 ec23643_11235_1_34

@[reducible] noncomputable def ec23643_11235_1_379 :
    Nat :=
  ec23643_11235_1_212 ec23643_11235_1_265

@[reducible] noncomputable def ec23643_11235_1_381 :
    Nat :=
  ec23643_11235_1_372 (nat_lit 1)

@[reducible] noncomputable def ec23643_11235_1_383 :
    Nat :=
  ec23643_11235_1_331 ec23643_11235_1_34

@[reducible] noncomputable def ec23643_11235_1_385 :
    Nat :=
  Nat.add ec23643_11235_1_230 ec23643_11235_1_218

@[reducible] noncomputable def ec23643_11235_1_386 :
    Nat :=
  Nat.mul (nat_lit 65536) ec23643_11235_1_368

@[reducible] noncomputable def ec23643_11235_1_387 :
    Nat :=
  Nat.add ec23643_11235_1_267 ec23643_11235_1_200

@[reducible] noncomputable def ec23643_11235_1_389 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9369)) ec23643_11235_1_355

@[reducible] noncomputable def ec23643_11235_1_390 :
    Nat :=
  ec23643_11235_1_3 ec23643_11235_1_364

@[reducible] noncomputable def ec23643_11235_1_392 :
    Nat :=
  ec23643_11235_1_3 ec23643_11235_1_356

@[reducible] noncomputable def ec23643_11235_1_394 :
    Nat :=
  ec23643_11235_1_0 ec23643_11235_1_363

@[reducible] noncomputable def ec23643_11235_1_396 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_11235_1_378

@[reducible] noncomputable def ec23643_11235_1_397 :
    Nat :=
  ec23643_11235_1_300 ec23643_11235_1_202

@[reducible] noncomputable def ec23643_11235_1_398 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec23643_11235_1_376

@[reducible] noncomputable def ec23643_11235_1_400 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_12

@[reducible] noncomputable def ec23643_11235_1_402 :
    Nat :=
  Nat.add ec23643_11235_1_243 ec23643_11235_1_264

@[reducible] noncomputable def ec23643_11235_1_403 :
    Nat :=
  Nat.mul (nat_lit 8) ec23643_11235_1_383

@[reducible] noncomputable def ec23643_11235_1_404 :
    Nat :=
  Nat.mul (nat_lit 70) ec23643_11235_1_381

@[reducible] noncomputable def ec23643_11235_1_405 :
    Nat :=
  ec23643_11235_1_299 ec23643_11235_1_202

@[reducible] noncomputable def ec23643_11235_1_406 :
    Nat :=
  Nat.add ec23643_11235_1_259 ec23643_11235_1_220

@[reducible] noncomputable def ec23643_11235_1_407 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_381

@[reducible] noncomputable def ec23643_11235_1_408 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_12

@[reducible] noncomputable def ec23643_11235_1_409 :
    Nat :=
  ec23643_11235_1_331 ec23643_11235_1_87

@[reducible] noncomputable def ec23643_11235_1_410 :
    Nat :=
  ec23643_11235_1_332 ec23643_11235_1_87

@[reducible] noncomputable def ec23643_11235_1_412 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_37

@[reducible] noncomputable def ec23643_11235_1_413 :
    Nat :=
  ec23643_11235_1_331 ec23643_11235_1_146

@[reducible] noncomputable def ec23643_11235_1_414 :
    Nat :=
  Nat.add ec23643_11235_1_293 ec23643_11235_1_240

@[reducible] noncomputable def ec23643_11235_1_415 :
    Nat :=
  Nat.add ec23643_11235_1_229 ec23643_11235_1_288

@[reducible] noncomputable def ec23643_11235_1_416 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_37

@[reducible] noncomputable def ec23643_11235_1_417 :
    Nat :=
  Nat.add ec23643_11235_1_219 ec23643_11235_1_292

@[reducible] noncomputable def ec23643_11235_1_418 :
    Nat :=
  Nat.add ec23643_11235_1_279 ec23643_11235_1_227

@[reducible] noncomputable def ec23643_11235_1_419 :
    Nat :=
  Nat.add ec23643_11235_1_241 ec23643_11235_1_278

@[reducible] noncomputable def ec23643_11235_1_420 :
    Nat :=
  ec23643_11235_1_299 ec23643_11235_1_223

@[reducible] noncomputable def ec23643_11235_1_421 :
    Nat :=
  Nat.add ec23643_11235_1_286 ec23643_11235_1_226

@[reducible] noncomputable def ec23643_11235_1_422 :
    Nat :=
  ec23643_11235_1_332 ec23643_11235_1_146

@[reducible] noncomputable def ec23643_11235_1_423 :
    Nat :=
  Nat.add ec23643_11235_1_287 ec23643_11235_1_228

@[reducible] noncomputable def ec23643_11235_1_424 :
    Nat :=
  Nat.add ec23643_11235_1_280 ec23643_11235_1_235

@[reducible] noncomputable def ec23643_11235_1_425 :
    Nat :=
  ec23643_11235_1_300 ec23643_11235_1_223

@[reducible] noncomputable def ec23643_11235_1_427 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 240840690626351905898495929)) ec23643_11235_1_407

@[reducible] noncomputable def ec23643_11235_1_428 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec23643_11235_1_406

@[reducible] noncomputable def ec23643_11235_1_431 :
    Nat :=
  ec23643_11235_1_17 ec23643_11235_1_402

@[reducible] noncomputable def ec23643_11235_1_432 :
    Nat :=
  ec23643_11235_1_332 ec23643_11235_1_171

@[reducible] noncomputable def ec23643_11235_1_433 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_84

@[reducible] noncomputable def ec23643_11235_1_434 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_11235_1_413

@[reducible] noncomputable def ec23643_11235_1_435 :
    Nat :=
  Nat.add (nat_lit 0) ec23643_11235_1_412

@[reducible] noncomputable def ec23643_11235_1_436 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_84

@[reducible] noncomputable def ec23643_11235_1_437 :
    Nat :=
  ec23643_11235_1_299 ec23643_11235_1_266

@[reducible] noncomputable def ec23643_11235_1_438 :
    Nat :=
  ec23643_11235_1_300 ec23643_11235_1_266

@[reducible] noncomputable def ec23643_11235_1_439 :
    Nat :=
  ec23643_11235_1_331 ec23643_11235_1_171

@[reducible] noncomputable def ec23643_11235_1_440 :
    Nat :=
  Nat.mul (nat_lit 3) ec23643_11235_1_422

@[reducible] noncomputable def ec23643_11235_1_441 :
    Nat :=
  ec23643_11235_1_17 ec23643_11235_1_414

@[reducible] noncomputable def ec23643_11235_1_442 :
    Nat :=
  ec23643_11235_1_23 ec23643_11235_1_421

@[reducible] noncomputable def ec23643_11235_1_443 :
    Nat :=
  ec23643_11235_1_23 ec23643_11235_1_418

@[reducible] noncomputable def ec23643_11235_1_444 :
    Nat :=
  ec23643_11235_1_21 ec23643_11235_1_419

@[reducible] noncomputable def ec23643_11235_1_445 :
    Nat :=
  ec23643_11235_1_17 ec23643_11235_1_423

@[reducible] noncomputable def ec23643_11235_1_446 :
    Nat :=
  ec23643_11235_1_17 ec23643_11235_1_415

@[reducible] noncomputable def ec23643_11235_1_448 :
    Nat :=
  ec23643_11235_1_23 ec23643_11235_1_424

@[reducible] noncomputable def ec23643_11235_1_449 :
    Nat :=
  ec23643_11235_1_17 ec23643_11235_1_417

@[reducible] noncomputable def ec23643_11235_1_450 :
    Nat :=
  ec23643_11235_1_332 ec23643_11235_1_245

@[reducible] noncomputable def ec23643_11235_1_451 :
    Nat :=
  Nat.add ec23643_11235_1_323 ec23643_11235_1_216

@[reducible] noncomputable def ec23643_11235_1_452 :
    Nat :=
  Nat.add ec23643_11235_1_298 ec23643_11235_1_274

@[reducible] noncomputable def ec23643_11235_1_453 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_118

@[reducible] noncomputable def ec23643_11235_1_454 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_118

@[reducible] noncomputable def ec23643_11235_1_455 :
    Nat :=
  ec23643_11235_1_331 ec23643_11235_1_245

@[reducible] noncomputable def ec23643_11235_1_456 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_435

@[reducible] noncomputable def ec23643_11235_1_457 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) ec23643_11235_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8400) ec23643_11235_1_15 ec23643_11235_1_318 ec23643_11235_1_194

@[reducible] noncomputable def ec23643_11235_1_458 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_186

@[reducible] noncomputable def ec23643_11235_1_459 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec23643_11235_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec23643_11235_1_25 ec23643_11235_1_318 ec23643_11235_1_172

@[reducible] noncomputable def ec23643_11235_1_460 :
    Nat :=
  ec23643_11235_1_331 ec23643_11235_1_256

@[reducible] noncomputable def ec23643_11235_1_462 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_186

@[reducible] noncomputable def ec23643_11235_1_463 :
    Nat :=
  ec23643_11235_1_332 ec23643_11235_1_256

@[reducible] noncomputable def ec23643_11235_1_466 :
    Nat :=
  Nat.mul (nat_lit 100) ec23643_11235_1_462

@[reducible] noncomputable def ec23643_11235_1_467 :
    Nat :=
  ec23643_11235_1_331 ec23643_11235_1_281

@[reducible] noncomputable def ec23643_11235_1_468 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_246

@[reducible] noncomputable def ec23643_11235_1_471 :
    Nat :=
  Nat.add ec23643_11235_1_252 ec23643_11235_1_337

@[reducible] noncomputable def ec23643_11235_1_472 :
    Nat :=
  ec23643_11235_1_332 ec23643_11235_1_281

@[reducible] noncomputable def ec23643_11235_1_473 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_246

@[reducible] noncomputable def ec23643_11235_1_474 :
    Nat :=
  Nat.mul (nat_lit 1) ec23643_11235_1_458

@[reducible] noncomputable def ec23643_11235_1_478 :
    Nat :=
  Nat.mul (nat_lit 256) ec23643_11235_1_468

@[reducible] noncomputable def ec23643_11235_1_479 :
    Nat :=
  ec23643_11235_1_331 ec23643_11235_1_309

@[reducible] noncomputable def ec23643_11235_1_480 :
    Nat :=
  ec23643_11235_1_332 ec23643_11235_1_309

@[reducible] noncomputable def ec23643_11235_1_481 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_254

@[reducible] noncomputable def ec23643_11235_1_487 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_289

@[reducible] noncomputable def ec23643_11235_1_489 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_289

@[reducible] noncomputable def ec23643_11235_1_490 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459

@[reducible] noncomputable def ec23643_11235_1_494 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec23643_11235_1_46) :=
  fun (d : Nat) ↦ ec23643_11235_1_81 (ec23643_11235_1_291 d) (ec23643_11235_1_313 d)

@[reducible] noncomputable def ec23643_11235_1_496 :
    Nat :=
  Nat.add ec23643_11235_1_294 ec23643_11235_1_387

@[reducible] noncomputable def ec23643_11235_1_497 :
    Nat :=
  Nat.add ec23643_11235_1_341 ec23643_11235_1_327

@[reducible] noncomputable def ec23643_11235_1_498 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_307

@[reducible] noncomputable def ec23643_11235_1_499 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_307

@[reducible] noncomputable def ec23643_11235_1_502 :
    Nat :=
  Nat.add ec23643_11235_1_206 ec23643_11235_1_451

@[reducible] noncomputable def ec23643_11235_1_503 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_326

@[reducible] noncomputable def ec23643_11235_1_504 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_326

@[reducible] noncomputable def ec23643_11235_1_505 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) ec23643_11235_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47600) ec23643_11235_1_34 ec23643_11235_1_318 ec23643_11235_1_315

@[reducible] noncomputable def ec23643_11235_1_506 :
    Nat :=
  ec23643_11235_1_21 ec23643_11235_1_496

@[reducible] noncomputable def ec23643_11235_1_507 :
    Nat :=
  ec23643_11235_1_3 ec23643_11235_1_497

@[reducible] noncomputable def ec23643_11235_1_509 :
    Nat :=
  Nat.add ec23643_11235_1_431 ec23643_11235_1_273

@[reducible] noncomputable def ec23643_11235_1_513 :
    Nat :=
  ec23643_11235_1_372 ec23643_11235_1_333

@[reducible] noncomputable def ec23643_11235_1_514 :
    Nat :=
  ec23643_11235_1_370 ec23643_11235_1_333

@[reducible] noncomputable def ec23643_11235_1_517 :
    Nat :=
  Nat.add ec23643_11235_1_321 ec23643_11235_1_397

@[reducible] noncomputable def ec23643_11235_1_518 :
    Nat :=
  Nat.add ec23643_11235_1_449 ec23643_11235_1_272

@[reducible] noncomputable def ec23643_11235_1_519 :
    Nat :=
  Nat.add ec23643_11235_1_420 ec23643_11235_1_310

@[reducible] noncomputable def ec23643_11235_1_521 :
    Nat :=
  Nat.mul (nat_lit 2) ec23643_11235_1_514

@[reducible] noncomputable def ec23643_11235_1_522 :
    Nat :=
  Nat.add ec23643_11235_1_446 ec23643_11235_1_271

@[reducible] noncomputable def ec23643_11235_1_524 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec23643_11235_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec23643_11235_1_38 ec23643_11235_1_318 ec23643_11235_1_348

@[reducible] noncomputable def ec23643_11235_1_525 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) ec23643_11235_1_35) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) ec23643_11235_1_35 ec23643_11235_1_318 ec23643_11235_1_349

@[reducible] noncomputable def ec23643_11235_1_526 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 744491600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) ec23643_11235_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 744491600) ec23643_11235_1_42 ec23643_11235_1_318 ec23643_11235_1_347

@[reducible] noncomputable def ec23643_11235_1_532 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (d : Nat) ↦ ec23643_11235_1_126 (ec23643_11235_1_494 d)

@[reducible] noncomputable def ec23643_11235_1_533 :
    Nat :=
  Nat.add ec23643_11235_1_350 ec23643_11235_1_390

@[reducible] noncomputable def ec23643_11235_1_534 :
    Nat :=
  Nat.add ec23643_11235_1_303 ec23643_11235_1_448

@[reducible] noncomputable def ec23643_11235_1_535 :
    Nat :=
  Nat.add ec23643_11235_1_353 ec23643_11235_1_375

@[reducible] noncomputable def ec23643_11235_1_537 :
    Nat :=
  Nat.add ec23643_11235_1_358 ec23643_11235_1_383

@[reducible] noncomputable def ec23643_11235_1_538 :
    Nat :=
  Nat.add ec23643_11235_1_297 ec23643_11235_1_442

@[reducible] noncomputable def ec23643_11235_1_542 :
    Nat :=
  ec23643_11235_1_3 ec23643_11235_1_517

@[reducible] noncomputable def ec23643_11235_1_544 :
    Nat :=
  Nat.add ec23643_11235_1_437 ec23643_11235_1_324

@[reducible] noncomputable def ec23643_11235_1_545 :
    Nat :=
  Nat.add ec23643_11235_1_409 ec23643_11235_1_365

@[reducible] noncomputable def ec23643_11235_1_546 :
    Nat :=
  Nat.add ec23643_11235_1_396 ec23643_11235_1_361

@[reducible] noncomputable def ec23643_11235_1_548 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_537

@[reducible] noncomputable def ec23643_11235_1_550 :
    Nat :=
  Nat.add ec23643_11235_1_377 ec23643_11235_1_405

@[reducible] noncomputable def ec23643_11235_1_551 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8)) ec23643_11235_1_546

@[reducible] noncomputable def ec23643_11235_1_553 :
    Nat :=
  ec23643_11235_1_3 ec23643_11235_1_550

@[reducible] noncomputable def ec23643_11235_1_558 :
    Nat :=
  Nat.add ec23643_11235_1_416 ec23643_11235_1_408

@[reducible] noncomputable def ec23643_11235_1_560 :
    Nat :=
  Nat.add ec23643_11235_1_410 ec23643_11235_1_434

@[reducible] noncomputable def ec23643_11235_1_562 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_558

@[reducible] noncomputable def ec23643_11235_1_564 :
    Nat :=
  Nat.add ec23643_11235_1_359 ec23643_11235_1_467

@[reducible] noncomputable def ec23643_11235_1_578 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_560

@[reducible] noncomputable def ec23643_11235_1_579 :
    Nat :=
  Nat.add ec23643_11235_1_441 ec23643_11235_1_428

@[reducible] noncomputable def ec23643_11235_1_580 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_564

@[reducible] noncomputable def ec23643_11235_1_583 :
    Nat :=
  Nat.add ec23643_11235_1_436 ec23643_11235_1_453

@[reducible] noncomputable def ec23643_11235_1_584 :
    Nat :=
  Nat.add ec23643_11235_1_398 ec23643_11235_1_473

@[reducible] noncomputable def ec23643_11235_1_585 :
    Nat :=
  Nat.add ec23643_11235_1_466 ec23643_11235_1_404

@[reducible] noncomputable def ec23643_11235_1_587 :
    Nat :=
  Nat.add ec23643_11235_1_450 ec23643_11235_1_439

@[reducible] noncomputable def ec23643_11235_1_588 :
    Nat :=
  Nat.add ec23643_11235_1_463 ec23643_11235_1_413

@[reducible] noncomputable def ec23643_11235_1_589 :
    Nat :=
  Nat.add ec23643_11235_1_427 ec23643_11235_1_456

@[reducible] noncomputable def ec23643_11235_1_592 :
    Nat :=
  Nat.add ec23643_11235_1_445 ec23643_11235_1_443

@[reducible] noncomputable def ec23643_11235_1_593 :
    Nat :=
  Nat.add ec23643_11235_1_440 ec23643_11235_1_455

@[reducible] noncomputable def ec23643_11235_1_595 :
    Nat :=
  Nat.add ec23643_11235_1_479 ec23643_11235_1_403

@[reducible] noncomputable def ec23643_11235_1_596 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_593

@[reducible] noncomputable def ec23643_11235_1_598 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_587

@[reducible] noncomputable def ec23643_11235_1_599 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13055999)) ec23643_11235_1_584

@[reducible] noncomputable def ec23643_11235_1_600 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_588

@[reducible] noncomputable def ec23643_11235_1_601 :
    Nat :=
  Nat.add ec23643_11235_1_322 ec23643_11235_1_535

@[reducible] noncomputable def ec23643_11235_1_602 :
    Nat :=
  Nat.add ec23643_11235_1_472 ec23643_11235_1_460

@[reducible] noncomputable def ec23643_11235_1_603 :
    Nat :=
  Nat.add ec23643_11235_1_454 ec23643_11235_1_481

@[reducible] noncomputable def ec23643_11235_1_604 :
    Nat :=
  ec23643_11235_1_3 ec23643_11235_1_601

@[reducible] noncomputable def ec23643_11235_1_605 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_602

@[reducible] noncomputable def ec23643_11235_1_611 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_603

@[reducible] noncomputable def ec23643_11235_1_620 :
    Nat :=
  Nat.add ec23643_11235_1_444 ec23643_11235_1_506

@[reducible] noncomputable def ec23643_11235_1_621 :
    Nat :=
  Nat.add ec23643_11235_1_386 ec23643_11235_1_544

@[reducible] noncomputable def ec23643_11235_1_622 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) ec23643_11235_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) ec23643_11235_1_79 ec23643_11235_1_330 ec23643_11235_1_524

@[reducible] noncomputable def ec23643_11235_1_625 :
    Nat :=
  Nat.add ec23643_11235_1_438 ec23643_11235_1_519

@[reducible] noncomputable def ec23643_11235_1_626 :
    Nat :=
  Nat.add ec23643_11235_1_503 ec23643_11235_1_474

@[reducible] noncomputable def ec23643_11235_1_627 :
    Nat :=
  ec23643_11235_1_0 ec23643_11235_1_625

@[reducible] noncomputable def ec23643_11235_1_630 :
    Nat :=
  Nat.add ec23643_11235_1_487 ec23643_11235_1_499

@[reducible] noncomputable def ec23643_11235_1_632 :
    Nat :=
  Nat.add ec23643_11235_1_478 ec23643_11235_1_513

@[reducible] noncomputable def ec23643_11235_1_633 :
    Nat :=
  Nat.add ec23643_11235_1_504 ec23643_11235_1_489

@[reducible] noncomputable def ec23643_11235_1_634 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_630

@[reducible] noncomputable def ec23643_11235_1_635 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 50999)) ec23643_11235_1_632

@[reducible] noncomputable def ec23643_11235_1_636 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_633

@[reducible] noncomputable def ec23643_11235_1_637 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622

@[reducible] noncomputable def ec23643_11235_1_649 :
    Nat :=
  Nat.add ec23643_11235_1_480 ec23643_11235_1_545

@[reducible] noncomputable def ec23643_11235_1_650 :
    Nat :=
  Nat.add ec23643_11235_1_521 ec23643_11235_1_499

@[reducible] noncomputable def ec23643_11235_1_651 :
    Nat :=
  Nat.add ec23643_11235_1_400 ec23643_11235_1_583

@[reducible] noncomputable def ec23643_11235_1_652 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_649

@[reducible] noncomputable def ec23643_11235_1_654 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25499)) ec23643_11235_1_650

@[reducible] noncomputable def ec23643_11235_1_662 :
    Nat :=
  Nat.add ec23643_11235_1_600 ec23643_11235_1_389

@[reducible] noncomputable def ec23643_11235_1_677 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_651

@[reducible] noncomputable def ec23643_11235_1_680 :
    Nat :=
  Nat.add ec23643_11235_1_507 ec23643_11235_1_542

@[reducible] noncomputable def ec23643_11235_1_681 :
    Nat :=
  Nat.add ec23643_11235_1_432 ec23643_11235_1_595

@[reducible] noncomputable def ec23643_11235_1_682 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_681

@[reducible] noncomputable def ec23643_11235_1_696 :
    Nat :=
  Nat.add ec23643_11235_1_433 ec23643_11235_1_626

@[reducible] noncomputable def ec23643_11235_1_698 :
    Nat :=
  ec23643_11235_1_10 ec23643_11235_1_696

@[reducible] noncomputable def ec23643_11235_1_709 :
    Nat :=
  Nat.add ec23643_11235_1_598 ec23643_11235_1_596

@[reducible] noncomputable def ec23643_11235_1_717 :
    Nat :=
  Nat.add ec23643_11235_1_627 ec23643_11235_1_553

@[reducible] noncomputable def ec23643_11235_1_718 :
    Nat :=
  Nat.add ec23643_11235_1_605 ec23643_11235_1_580

@[reducible] noncomputable def ec23643_11235_1_730 :
    Nat :=
  Nat.add ec23643_11235_1_604 ec23643_11235_1_621

@[reducible] noncomputable def ec23643_11235_1_731 :
    Nat :=
  Nat.add ec23643_11235_1_636 ec23643_11235_1_589

@[reducible] noncomputable def ec23643_11235_1_734 :
    Nat :=
  Nat.add ec23643_11235_1_677 ec23643_11235_1_599

@[reducible] noncomputable def ec23643_11235_1_740 :
    Nat :=
  Nat.add ec23643_11235_1_634 ec23643_11235_1_654

@[reducible] noncomputable def ec23643_11235_1_741 :
    Nat :=
  Nat.add ec23643_11235_1_533 ec23643_11235_1_717

@[reducible] noncomputable def ec23643_11235_1_742 :
    Nat :=
  Nat.add ec23643_11235_1_551 ec23643_11235_1_718

@[reducible] noncomputable def ec23643_11235_1_743 :
    Nat :=
  Nat.add ec23643_11235_1_652 ec23643_11235_1_682

@[reducible] noncomputable def ec23643_11235_1_745 :
    Nat :=
  Nat.add ec23643_11235_1_578 ec23643_11235_1_709

@[reducible] noncomputable def ec23643_11235_1_747 :
    Nat :=
  Nat.add ec23643_11235_1_698 ec23643_11235_1_635

@[reducible] noncomputable def ec23643_11235_1_753 :
    Nat :=
  Nat.add ec23643_11235_1_611 ec23643_11235_1_734

@[reducible] noncomputable def ec23643_11235_1_757 :
    Nat :=
  Nat.add ec23643_11235_1_585 ec23643_11235_1_740

@[reducible] noncomputable def ec23643_11235_1_770 :
    Nat :=
  Nat.add ec23643_11235_1_730 ec23643_11235_1_680

@[reducible] noncomputable def ec23643_11235_1_771 :
    Nat :=
  Nat.add ec23643_11235_1_548 ec23643_11235_1_743

@[reducible] noncomputable def ec23643_11235_1_774 :
    Nat :=
  Nat.add ec23643_11235_1_562 ec23643_11235_1_747

@[reducible] noncomputable def ec23643_11235_1_778 :
    Nat :=
  Nat.add ec23643_11235_1_662 ec23643_11235_1_742

@[reducible] noncomputable def ec23643_11235_1_802 :
    Nat :=
  Nat.add ec23643_11235_1_731 ec23643_11235_1_757

@[reducible] noncomputable def ec23643_11235_1_809 :
    Nat :=
  Nat.add ec23643_11235_1_745 ec23643_11235_1_771

@[reducible] noncomputable def ec23643_11235_1_826 :
    Nat :=
  Nat.add ec23643_11235_1_753 ec23643_11235_1_774

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end


