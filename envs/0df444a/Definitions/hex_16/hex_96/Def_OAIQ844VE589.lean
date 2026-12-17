-- Prove2me | Definitions.hex_16.hex_96.Def_OAIQ844VE589
-- name    : OAIQ844VE589
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:59:15.368715+00:00
-- url     : https://prove2.me/theorems/1696b3b2-3c97-57c8-8f88-85b30c261997
-- title:
--   Definitions bundle OAIQ844VE589 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 717 declarations of OpenAI's Lean: 362 definitions and 355 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1000`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1002`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1004`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1005`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1007`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1022`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1023`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1024`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1026`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1028`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1034`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1042`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1049`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1058`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1083`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan.ec53021_3195_1_1197` and 322 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_NetworkExistence`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE576` and `OAIQ844VE581` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE593`.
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
import Definitions.hex_f0.hex_9b.Def_OAIQ844VE576
import Definitions.hex_83.hex_93.Def_OAIQ844VE581

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_NetworkExistence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of simultaneous transports at the simulation primes

Ordinary box expansion gives a common transport from the initial box
to an intermediate box. From there, expand to the scale of the padding
list, realize the central translation, and return along the translated
expansion. At each helper the second transport agrees with the target
modulo a prime power. Both transports use integer matrices.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real Filter

attribute [local instance] s_ne_zero

/-! ## Three scales besides those internal to `CentralTransport` -/

variable (P : ProbeParameters)

variable {P} (r : Plan P)

namespace Plan

@[reducible] noncomputable def ec53021_3195_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_144

@[reducible] noncomputable def ec53021_3195_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_155

@[reducible] noncomputable def ec53021_3195_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_135

@[reducible] noncomputable def ec53021_3195_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_135

@[reducible] noncomputable def ec53021_3195_1_231 :
    Nat :=
  ec53021_3195_1_171 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_244 :
    Nat :=
  ec53021_3195_1_180 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_262 :
    Nat :=
  ec53021_3195_1_182 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_267 :
    Nat :=
  ec53021_3195_1_183 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_276 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_241

@[reducible] noncomputable def ec53021_3195_1_280 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_260

@[reducible] noncomputable def ec53021_3195_1_281 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_239

@[reducible] noncomputable def ec53021_3195_1_282 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_239

@[reducible] noncomputable def ec53021_3195_1_283 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_260

@[reducible] noncomputable def ec53021_3195_1_285 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_241

@[reducible] noncomputable def ec53021_3195_1_296 :
    Nat :=
  ec53021_3195_1_183 ec53021_3195_1_3

@[reducible] noncomputable def ec53021_3195_1_305 :
    Nat :=
  Nat.mul (nat_lit 189033728) ec53021_3195_1_262

@[reducible] noncomputable def ec53021_3195_1_308 :
    Nat :=
  ec53021_3195_1_281 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_311 :
    Nat :=
  ec53021_3195_1_285 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_317 :
    Nat :=
  ec53021_3195_1_280 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_331 :
    Nat :=
  ec53021_3195_1_276 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_336 :
    Nat :=
  ec53021_3195_1_182 ec53021_3195_1_3

@[reducible] noncomputable def ec53021_3195_1_345 :
    Nat :=
  ec53021_3195_1_283 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_347 :
    Nat :=
  Nat.mul (nat_lit 742509) ec53021_3195_1_267

@[reducible] noncomputable def ec53021_3195_1_351 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec53021_3195_1_262

@[reducible] noncomputable def ec53021_3195_1_369 :
    Nat :=
  ec53021_3195_1_282 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_384 :
    Nat :=
  Nat.mul (nat_lit 742509) ec53021_3195_1_345

@[reducible] noncomputable def ec53021_3195_1_386 :
    Nat :=
  ec53021_3195_1_285 ec53021_3195_1_0

@[reducible] noncomputable def ec53021_3195_1_387 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_336

@[reducible] noncomputable def ec53021_3195_1_388 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_317

@[reducible] noncomputable def ec53021_3195_1_391 :
    Nat :=
  ec53021_3195_1_276 ec53021_3195_1_0

@[reducible] noncomputable def ec53021_3195_1_396 :
    Nat :=
  Nat.mul (nat_lit 7) ec53021_3195_1_311

@[reducible] noncomputable def ec53021_3195_1_397 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_311

@[reducible] noncomputable def ec53021_3195_1_410 :
    Nat :=
  Nat.mul (nat_lit 65536) ec53021_3195_1_296

@[reducible] noncomputable def ec53021_3195_1_412 :
    Nat :=
  ec53021_3195_1_281 ec53021_3195_1_19

@[reducible] noncomputable def ec53021_3195_1_416 :
    Nat :=
  ec53021_3195_1_283 ec53021_3195_1_33

@[reducible] noncomputable def ec53021_3195_1_421 :
    Nat :=
  Nat.mul (nat_lit 87975) ec53021_3195_1_308

@[reducible] noncomputable def ec53021_3195_1_425 :
    Nat :=
  Nat.mul (nat_lit 38709) ec53021_3195_1_331

@[reducible] noncomputable def ec53021_3195_1_426 :
    Nat :=
  Nat.mul (nat_lit 7) ec53021_3195_1_317

@[reducible] noncomputable def ec53021_3195_1_431 :
    Nat :=
  ec53021_3195_1_280 ec53021_3195_1_33

@[reducible] noncomputable def ec53021_3195_1_434 :
    Nat :=
  Nat.mul (nat_lit 38709) ec53021_3195_1_308

@[reducible] noncomputable def ec53021_3195_1_441 :
    Nat :=
  ec53021_3195_1_183 ec53021_3195_1_60

@[reducible] noncomputable def ec53021_3195_1_442 :
    Nat :=
  ec53021_3195_1_282 ec53021_3195_1_19

@[reducible] noncomputable def ec53021_3195_1_454 :
    Nat :=
  ec53021_3195_1_281 ec53021_3195_1_64

@[reducible] noncomputable def ec53021_3195_1_459 :
    Nat :=
  ec53021_3195_1_285 ec53021_3195_1_72

@[reducible] noncomputable def ec53021_3195_1_464 :
    Nat :=
  Nat.add ec53021_3195_1_391 (nat_lit 0)

@[reducible] noncomputable def ec53021_3195_1_466 :
    Nat :=
  ec53021_3195_1_280 ec53021_3195_1_78

@[reducible] noncomputable def ec53021_3195_1_470 :
    Nat :=
  ec53021_3195_1_282 ec53021_3195_1_64

@[reducible] noncomputable def ec53021_3195_1_475 :
    Nat :=
  Nat.add ec53021_3195_1_416 (nat_lit 0)

@[reducible] noncomputable def ec53021_3195_1_481 :
    Nat :=
  ec53021_3195_1_276 ec53021_3195_1_72

@[reducible] noncomputable def ec53021_3195_1_485 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 272401)) ec53021_3195_1_397

@[reducible] noncomputable def ec53021_3195_1_486 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7310401)) ec53021_3195_1_388

@[reducible] noncomputable def ec53021_3195_1_487 :
    Nat :=
  ec53021_3195_1_281 ec53021_3195_1_158

@[reducible] noncomputable def ec53021_3195_1_489 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_466

@[reducible] noncomputable def ec53021_3195_1_493 :
    Nat :=
  ec53021_3195_1_285 ec53021_3195_1_140

@[reducible] noncomputable def ec53021_3195_1_496 :
    Nat :=
  ec53021_3195_1_283 ec53021_3195_1_124

@[reducible] noncomputable def ec53021_3195_1_497 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_470

@[reducible] noncomputable def ec53021_3195_1_504 :
    Nat :=
  ec53021_3195_1_280 ec53021_3195_1_124

@[reducible] noncomputable def ec53021_3195_1_506 :
    Nat :=
  ec53021_3195_1_282 ec53021_3195_1_158

@[reducible] noncomputable def ec53021_3195_1_507 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_3195_1_481

@[reducible] noncomputable def ec53021_3195_1_511 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_3195_1_459

@[reducible] noncomputable def ec53021_3195_1_512 :
    Nat :=
  ec53021_3195_1_42 ec53021_3195_1_464

@[reducible] noncomputable def ec53021_3195_1_513 :
    Nat :=
  ec53021_3195_1_42 ec53021_3195_1_475

@[reducible] noncomputable def ec53021_3195_1_519 :
    Nat :=
  Nat.mul (nat_lit 10) ec53021_3195_1_496

@[reducible] noncomputable def ec53021_3195_1_520 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_493

@[reducible] noncomputable def ec53021_3195_1_521 :
    Nat :=
  Nat.mul (nat_lit 64) ec53021_3195_1_504

@[reducible] noncomputable def ec53021_3195_1_527 :
    Nat :=
  Nat.mul (nat_lit 32) ec53021_3195_1_506

@[reducible] noncomputable def ec53021_3195_1_565 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_544

@[reducible] noncomputable def ec53021_3195_1_568 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_544

@[reducible] noncomputable def ec53021_3195_1_574 :
    Nat :=
  ec53021_3195_1_565 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_584 :
    Nat :=
  ec53021_3195_1_568 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_608 :
    Nat :=
  Nat.add ec53021_3195_1_441 ec53021_3195_1_351

@[reducible] noncomputable def ec53021_3195_1_610 :
    Nat :=
  Nat.add ec53021_3195_1_347 ec53021_3195_1_387

@[reducible] noncomputable def ec53021_3195_1_611 :
    Nat :=
  ec53021_3195_1_568 ec53021_3195_1_35

@[reducible] noncomputable def ec53021_3195_1_615 :
    Nat :=
  Nat.mul (nat_lit 70) ec53021_3195_1_574

@[reducible] noncomputable def ec53021_3195_1_617 :
    Nat :=
  ec53021_3195_1_565 ec53021_3195_1_35

@[reducible] noncomputable def ec53021_3195_1_621 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_574

@[reducible] noncomputable def ec53021_3195_1_627 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec53021_3195_1_584

@[reducible] noncomputable def ec53021_3195_1_636 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_623

@[reducible] noncomputable def ec53021_3195_1_637 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_623

@[reducible] noncomputable def ec53021_3195_1_650 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_617

@[reducible] noncomputable def ec53021_3195_1_655 :
    Nat :=
  ec53021_3195_1_565 ec53021_3195_1_61

@[reducible] noncomputable def ec53021_3195_1_663 :
    Nat :=
  ec53021_3195_1_636 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_666 :
    Nat :=
  ec53021_3195_1_637 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_670 :
    Nat :=
  ec53021_3195_1_568 ec53021_3195_1_61

@[reducible] noncomputable def ec53021_3195_1_671 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_638

@[reducible] noncomputable def ec53021_3195_1_675 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 120892581961462917470617529)) ec53021_3195_1_621

@[reducible] noncomputable def ec53021_3195_1_676 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_652

@[reducible] noncomputable def ec53021_3195_1_677 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_638

@[reducible] noncomputable def ec53021_3195_1_679 :
    Nat :=
  ec53021_3195_1_25 ec53021_3195_1_610

@[reducible] noncomputable def ec53021_3195_1_681 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_652

@[reducible] noncomputable def ec53021_3195_1_683 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_663

@[reducible] noncomputable def ec53021_3195_1_685 :
    Nat :=
  ec53021_3195_1_677 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_686 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_34

@[reducible] noncomputable def ec53021_3195_1_688 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3195_1_666

@[reducible] noncomputable def ec53021_3195_1_690 :
    Nat :=
  ec53021_3195_1_676 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_694 :
    Nat :=
  ec53021_3195_1_671 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_696 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_670

@[reducible] noncomputable def ec53021_3195_1_697 :
    Nat :=
  ec53021_3195_1_681 (nat_lit 1)

@[reducible] noncomputable def ec53021_3195_1_698 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_34

@[reducible] noncomputable def ec53021_3195_1_700 :
    Nat :=
  ec53021_3195_1_568 ec53021_3195_1_139

@[reducible] noncomputable def ec53021_3195_1_702 :
    Nat :=
  ec53021_3195_1_565 ec53021_3195_1_139

@[reducible] noncomputable def ec53021_3195_1_715 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3195_1_686

@[reducible] noncomputable def ec53021_3195_1_717 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_22

@[reducible] noncomputable def ec53021_3195_1_720 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3195_1_694

@[reducible] noncomputable def ec53021_3195_1_722 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_84

@[reducible] noncomputable def ec53021_3195_1_723 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_7

@[reducible] noncomputable def ec53021_3195_1_724 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_698

@[reducible] noncomputable def ec53021_3195_1_726 :
    Nat :=
  Nat.mul (nat_lit 8) ec53021_3195_1_698

@[reducible] noncomputable def ec53021_3195_1_727 :
    Nat :=
  Nat.mul (nat_lit 69) ec53021_3195_1_690

@[reducible] noncomputable def ec53021_3195_1_728 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_22

@[reducible] noncomputable def ec53021_3195_1_729 :
    Nat :=
  ec53021_3195_1_565 ec53021_3195_1_238

@[reducible] noncomputable def ec53021_3195_1_732 :
    Nat :=
  ec53021_3195_1_568 ec53021_3195_1_238

@[reducible] noncomputable def ec53021_3195_1_734 :
    Nat :=
  Nat.add ec53021_3195_1_507 ec53021_3195_1_396

@[reducible] noncomputable def ec53021_3195_1_735 :
    Nat :=
  Nat.add ec53021_3195_1_384 ec53021_3195_1_489

@[reducible] noncomputable def ec53021_3195_1_736 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_697

@[reducible] noncomputable def ec53021_3195_1_739 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_7

@[reducible] noncomputable def ec53021_3195_1_741 :
    Nat :=
  Nat.add ec53021_3195_1_434 ec53021_3195_1_497

@[reducible] noncomputable def ec53021_3195_1_742 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_84

@[reducible] noncomputable def ec53021_3195_1_744 :
    Nat :=
  Nat.add (nat_lit 0) ec53021_3195_1_685

@[reducible] noncomputable def ec53021_3195_1_747 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16591946)) ec53021_3195_1_683

@[reducible] noncomputable def ec53021_3195_1_749 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_728

@[reducible] noncomputable def ec53021_3195_1_751 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3195_1_739

@[reducible] noncomputable def ec53021_3195_1_753 :
    Nat :=
  Nat.add ec53021_3195_1_425 ec53021_3195_1_520

@[reducible] noncomputable def ec53021_3195_1_754 :
    Nat :=
  Nat.mul (nat_lit 1) ec53021_3195_1_728

@[reducible] noncomputable def ec53021_3195_1_755 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_97

@[reducible] noncomputable def ec53021_3195_1_756 :
    Nat :=
  Nat.mul (nat_lit 1) ec53021_3195_1_729

@[reducible] noncomputable def ec53021_3195_1_757 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_723

@[reducible] noncomputable def ec53021_3195_1_758 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_86

@[reducible] noncomputable def ec53021_3195_1_759 :
    Nat :=
  Nat.add ec53021_3195_1_454 ec53021_3195_1_487

@[reducible] noncomputable def ec53021_3195_1_760 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_130

@[reducible] noncomputable def ec53021_3195_1_762 :
    Nat :=
  Nat.mul (nat_lit 100) ec53021_3195_1_732

@[reducible] noncomputable def ec53021_3195_1_764 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_97

@[reducible] noncomputable def ec53021_3195_1_765 :
    Nat :=
  Nat.add ec53021_3195_1_519 ec53021_3195_1_426

@[reducible] noncomputable def ec53021_3195_1_766 :
    Nat :=
  ec53021_3195_1_565 ec53021_3195_1_360

@[reducible] noncomputable def ec53021_3195_1_767 :
    Nat :=
  Nat.mul (nat_lit 594) ec53021_3195_1_717

@[reducible] noncomputable def ec53021_3195_1_768 :
    Nat :=
  ec53021_3195_1_568 ec53021_3195_1_360

@[reducible] noncomputable def ec53021_3195_1_770 :
    Nat :=
  Nat.add ec53021_3195_1_421 ec53021_3195_1_527

@[reducible] noncomputable def ec53021_3195_1_771 :
    Nat :=
  Nat.mul (nat_lit 8) ec53021_3195_1_723

@[reducible] noncomputable def ec53021_3195_1_772 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_130

@[reducible] noncomputable def ec53021_3195_1_776 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 932396)) ec53021_3195_1_736

@[reducible] noncomputable def ec53021_3195_1_777 :
    Nat :=
  ec53021_3195_1_10 ec53021_3195_1_735

@[reducible] noncomputable def ec53021_3195_1_780 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 787358)) ec53021_3195_1_744

@[reducible] noncomputable def ec53021_3195_1_782 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31)) ec53021_3195_1_741

@[reducible] noncomputable def ec53021_3195_1_783 :
    Nat :=
  ec53021_3195_1_4 ec53021_3195_1_734

@[reducible] noncomputable def ec53021_3195_1_788 :
    Nat :=
  Nat.mul (nat_lit 2) ec53021_3195_1_768

@[reducible] noncomputable def ec53021_3195_1_789 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_127

@[reducible] noncomputable def ec53021_3195_1_790 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_228

@[reducible] noncomputable def ec53021_3195_1_793 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_127

@[reducible] noncomputable def ec53021_3195_1_794 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_147

@[reducible] noncomputable def ec53021_3195_1_795 :
    Nat :=
  ec53021_3195_1_565 ec53021_3195_1_433

@[reducible] noncomputable def ec53021_3195_1_797 :
    Nat :=
  ec53021_3195_1_568 ec53021_3195_1_433

@[reducible] noncomputable def ec53021_3195_1_799 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_228

@[reducible] noncomputable def ec53021_3195_1_806 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_147

@[reducible] noncomputable def ec53021_3195_1_808 :
    Nat :=
  ec53021_3195_1_10 ec53021_3195_1_753

@[reducible] noncomputable def ec53021_3195_1_809 :
    Nat :=
  ec53021_3195_1_4 ec53021_3195_1_765

@[reducible] noncomputable def ec53021_3195_1_810 :
    Nat :=
  ec53021_3195_1_23 ec53021_3195_1_770

@[reducible] noncomputable def ec53021_3195_1_816 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_229

@[reducible] noncomputable def ec53021_3195_1_820 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_294

@[reducible] noncomputable def ec53021_3195_1_821 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_230

@[reducible] noncomputable def ec53021_3195_1_823 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_230

@[reducible] noncomputable def ec53021_3195_1_825 :
    Nat :=
  ec53021_3195_1_568 ec53021_3195_1_452

@[reducible] noncomputable def ec53021_3195_1_826 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_793

@[reducible] noncomputable def ec53021_3195_1_828 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_229

@[reducible] noncomputable def ec53021_3195_1_831 :
    Nat :=
  ec53021_3195_1_565 ec53021_3195_1_452

@[reducible] noncomputable def ec53021_3195_1_839 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_341

@[reducible] noncomputable def ec53021_3195_1_840 :
    Nat :=
  Nat.mul (nat_lit 11) ec53021_3195_1_821

@[reducible] noncomputable def ec53021_3195_1_843 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_362

@[reducible] noncomputable def ec53021_3195_1_844 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_440

@[reducible] noncomputable def ec53021_3195_1_845 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_440

@[reducible] noncomputable def ec53021_3195_1_847 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_341

@[reducible] noncomputable def ec53021_3195_1_850 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_362

@[reducible] noncomputable def ec53021_3195_1_851 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_828

@[reducible] noncomputable def ec53021_3195_1_853 :
    Nat :=
  ec53021_3195_1_565 ec53021_3195_1_509

@[reducible] noncomputable def ec53021_3195_1_855 :
    Nat :=
  Nat.add ec53021_3195_1_410 ec53021_3195_1_608

@[reducible] noncomputable def ec53021_3195_1_869 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_424

@[reducible] noncomputable def ec53021_3195_1_870 :
    Nat :=
  ec53021_3195_1_568 ec53021_3195_1_531

@[reducible] noncomputable def ec53021_3195_1_873 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_473

@[reducible] noncomputable def ec53021_3195_1_878 :
    Nat :=
  Nat.mul (nat_lit 220) ec53021_3195_1_850

@[reducible] noncomputable def ec53021_3195_1_881 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_424

@[reducible] noncomputable def ec53021_3195_1_882 :
    Nat :=
  Nat.mul (nat_lit 11) ec53021_3195_1_843

@[reducible] noncomputable def ec53021_3195_1_883 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_382

@[reducible] noncomputable def ec53021_3195_1_885 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_473

@[reducible] noncomputable def ec53021_3195_1_887 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_844

@[reducible] noncomputable def ec53021_3195_1_890 :
    Nat :=
  Nat.mul (nat_lit 200) ec53021_3195_1_843

@[reducible] noncomputable def ec53021_3195_1_891 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_845

@[reducible] noncomputable def ec53021_3195_1_893 :
    Nat :=
  ec53021_3195_1_565 ec53021_3195_1_531

@[reducible] noncomputable def ec53021_3195_1_895 :
    Nat :=
  ec53021_3195_1_23 ec53021_3195_1_855

@[reducible] noncomputable def ec53021_3195_1_900 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_478

@[reducible] noncomputable def ec53021_3195_1_901 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_478

@[reducible] noncomputable def ec53021_3195_1_903 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_469

@[reducible] noncomputable def ec53021_3195_1_904 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_494

@[reducible] noncomputable def ec53021_3195_1_905 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_469

@[reducible] noncomputable def ec53021_3195_1_907 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_494

@[reducible] noncomputable def ec53021_3195_1_920 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_508

@[reducible] noncomputable def ec53021_3195_1_921 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_508

@[reducible] noncomputable def ec53021_3195_1_924 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_492

@[reducible] noncomputable def ec53021_3195_1_927 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_907

@[reducible] noncomputable def ec53021_3195_1_929 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_518

@[reducible] noncomputable def ec53021_3195_1_935 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_518

@[reducible] noncomputable def ec53021_3195_1_939 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_492

@[reducible] noncomputable def ec53021_3195_1_952 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_516

@[reducible] noncomputable def ec53021_3195_1_953 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_547

@[reducible] noncomputable def ec53021_3195_1_954 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_516

@[reducible] noncomputable def ec53021_3195_1_955 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_514

@[reducible] noncomputable def ec53021_3195_1_956 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_547

@[reducible] noncomputable def ec53021_3195_1_960 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_514

@[reducible] noncomputable def ec53021_3195_1_961 :
    Nat :=
  Nat.add ec53021_3195_1_759 ec53021_3195_1_442

@[reducible] noncomputable def ec53021_3195_1_976 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_553

@[reducible] noncomputable def ec53021_3195_1_978 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_556

@[reducible] noncomputable def ec53021_3195_1_981 :
    Nat :=
  Nat.mul (nat_lit 200) ec53021_3195_1_956

@[reducible] noncomputable def ec53021_3195_1_982 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_556

@[reducible] noncomputable def ec53021_3195_1_983 :
    Nat :=
  ec53021_3195_1_636 ec53021_3195_1_587

@[reducible] noncomputable def ec53021_3195_1_986 :
    Nat :=
  ec53021_3195_1_637 ec53021_3195_1_587

@[reducible] noncomputable def ec53021_3195_1_987 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_553

@[reducible] noncomputable def ec53021_3195_1_990 :
    Nat :=
  Nat.mul (nat_lit 11) ec53021_3195_1_953

@[reducible] noncomputable def ec53021_3195_1_994 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191)) ec53021_3195_1_961

@[reducible] noncomputable def ec53021_3195_1_998 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_576

@[reducible] noncomputable def ec53021_3195_1_1000 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_571

@[reducible] noncomputable def ec53021_3195_1_1002 :
    Nat :=
  Nat.add ec53021_3195_1_777 ec53021_3195_1_486

@[reducible] noncomputable def ec53021_3195_1_1004 :
    Nat :=
  Nat.add ec53021_3195_1_627 ec53021_3195_1_611

@[reducible] noncomputable def ec53021_3195_1_1005 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_571

@[reducible] noncomputable def ec53021_3195_1_1007 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_576

@[reducible] noncomputable def ec53021_3195_1_1022 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_998

@[reducible] noncomputable def ec53021_3195_1_1023 :
    Nat :=
  Nat.add ec53021_3195_1_512 ec53021_3195_1_783

@[reducible] noncomputable def ec53021_3195_1_1024 :
    Nat :=
  ec53021_3195_1_681 ec53021_3195_1_619

@[reducible] noncomputable def ec53021_3195_1_1026 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_1000

@[reducible] noncomputable def ec53021_3195_1_1028 :
    Nat :=
  Nat.mul (nat_lit 256) ec53021_3195_1_1007

@[reducible] noncomputable def ec53021_3195_1_1030 :
    Nat :=
  ec53021_3195_1_676 ec53021_3195_1_619

@[reducible] noncomputable def ec53021_3195_1_1033 :
    Nat :=
  ec53021_3195_1_671 ec53021_3195_1_618

@[reducible] noncomputable def ec53021_3195_1_1034 :
    Nat :=
  Nat.add ec53021_3195_1_808 ec53021_3195_1_485

@[reducible] noncomputable def ec53021_3195_1_1037 :
    Nat :=
  Nat.mul (nat_lit 6) ec53021_3195_1_1005

@[reducible] noncomputable def ec53021_3195_1_1039 :
    Nat :=
  ec53021_3195_1_677 ec53021_3195_1_618

@[reducible] noncomputable def ec53021_3195_1_1042 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599)) ec53021_3195_1_1004

@[reducible] noncomputable def ec53021_3195_1_1049 :
    Nat :=
  Nat.add ec53021_3195_1_650 ec53021_3195_1_655

@[reducible] noncomputable def ec53021_3195_1_1058 :
    Nat :=
  Nat.add ec53021_3195_1_513 ec53021_3195_1_809

@[reducible] noncomputable def ec53021_3195_1_1083 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25599)) ec53021_3195_1_1049

@[reducible] noncomputable def ec53021_3195_1_1100 :
    Nat :=
  Nat.add ec53021_3195_1_762 ec53021_3195_1_615

@[reducible] noncomputable def ec53021_3195_1_1117 :
    Nat :=
  Nat.add ec53021_3195_1_688 ec53021_3195_1_724

@[reducible] noncomputable def ec53021_3195_1_1132 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 240462)) ec53021_3195_1_1117

@[reducible] noncomputable def ec53021_3195_1_1139 :
    Nat :=
  Nat.add ec53021_3195_1_720 ec53021_3195_1_749

@[reducible] noncomputable def ec53021_3195_1_1141 :
    Nat :=
  Nat.add ec53021_3195_1_727 ec53021_3195_1_757

@[reducible] noncomputable def ec53021_3195_1_1142 :
    Nat :=
  Nat.add ec53021_3195_1_788 ec53021_3195_1_702

@[reducible] noncomputable def ec53021_3195_1_1154 :
    Nat :=
  Nat.add ec53021_3195_1_739 ec53021_3195_1_789

@[reducible] noncomputable def ec53021_3195_1_1156 :
    Nat :=
  Nat.add ec53021_3195_1_825 ec53021_3195_1_700

@[reducible] noncomputable def ec53021_3195_1_1161 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11410)) ec53021_3195_1_1139

@[reducible] noncomputable def ec53021_3195_1_1163 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_1142

@[reducible] noncomputable def ec53021_3195_1_1164 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13512)) ec53021_3195_1_1141

@[reducible] noncomputable def ec53021_3195_1_1168 :
    Nat :=
  Nat.add ec53021_3195_1_717 ec53021_3195_1_816

@[reducible] noncomputable def ec53021_3195_1_1170 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_1156

@[reducible] noncomputable def ec53021_3195_1_1172 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 422399)) ec53021_3195_1_1154

@[reducible] noncomputable def ec53021_3195_1_1177 :
    Nat :=
  Nat.add ec53021_3195_1_764 ec53021_3195_1_823

@[reducible] noncomputable def ec53021_3195_1_1179 :
    Nat :=
  Nat.add ec53021_3195_1_696 ec53021_3195_1_870

@[reducible] noncomputable def ec53021_3195_1_1181 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 345599)) ec53021_3195_1_1168

@[reducible] noncomputable def ec53021_3195_1_1185 :
    Nat :=
  Nat.add ec53021_3195_1_715 ec53021_3195_1_891

@[reducible] noncomputable def ec53021_3195_1_1191 :
    Nat :=
  Nat.add ec53021_3195_1_839 ec53021_3195_1_755

@[reducible] noncomputable def ec53021_3195_1_1193 :
    Nat :=
  Nat.add ec53021_3195_1_686 ec53021_3195_1_904

@[reducible] noncomputable def ec53021_3195_1_1197 :
    Nat :=
  Nat.add ec53021_3195_1_797 ec53021_3195_1_831

@[reducible] noncomputable def ec53021_3195_1_1199 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_1179

@[reducible] noncomputable def ec53021_3195_1_1202 :
    Nat :=
  ec53021_3195_1_45 ec53021_3195_1_1177

@[reducible] noncomputable def ec53021_3195_1_1209 :
    Nat :=
  Nat.add ec53021_3195_1_878 ec53021_3195_1_758

@[reducible] noncomputable def ec53021_3195_1_1214 :
    Nat :=
  Nat.add ec53021_3195_1_766 ec53021_3195_1_893

@[reducible] noncomputable def ec53021_3195_1_1215 :
    Nat :=
  Nat.add ec53021_3195_1_794 ec53021_3195_1_843

@[reducible] noncomputable def ec53021_3195_1_1222 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_1197

@[reducible] noncomputable def ec53021_3195_1_1223 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 28349)) ec53021_3195_1_1185

@[reducible] noncomputable def ec53021_3195_1_1224 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7257599)) ec53021_3195_1_1193

@[reducible] noncomputable def ec53021_3195_1_1225 :
    Nat :=
  ec53021_3195_1_45 ec53021_3195_1_1191

@[reducible] noncomputable def ec53021_3195_1_1229 :
    Nat :=
  Nat.add ec53021_3195_1_887 ec53021_3195_1_799

@[reducible] noncomputable def ec53021_3195_1_1230 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1209

@[reducible] noncomputable def ec53021_3195_1_1231 :
    Nat :=
  ec53021_3195_1_27 ec53021_3195_1_1215

@[reducible] noncomputable def ec53021_3195_1_1233 :
    Nat :=
  ec53021_3195_1_52 ec53021_3195_1_1214

theorem ec53021_3195_1_1236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 156884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 156884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 156884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_126 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P)

theorem ec53021_3195_1_1237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 156884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 156884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 156884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_126 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P)

theorem ec53021_3195_1_1238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 156884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 156884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 156884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P)

theorem ec53021_3195_1_1239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P) ec53021_3195_1_126 (ec53021_3195_1_1171 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P)

@[reducible] noncomputable def ec53021_3195_1_1240 :
    Nat :=
  Nat.add ec53021_3195_1_772 ec53021_3195_1_935

@[reducible] noncomputable def ec53021_3195_1_1241 :
    Nat :=
  Nat.add ec53021_3195_1_900 ec53021_3195_1_806

theorem ec53021_3195_1_1242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1235 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1235 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1235 P)

theorem ec53021_3195_1_1244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1235 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1235 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1235 P)

@[reducible] noncomputable def ec53021_3195_1_1246 :
    Nat :=
  ec53021_3195_1_13 ec53021_3195_1_1229

@[reducible] noncomputable def ec53021_3195_1_1250 :
    Nat :=
  Nat.add ec53021_3195_1_927 ec53021_3195_1_790

@[reducible] noncomputable def ec53021_3195_1_1252 :
    Nat :=
  Nat.add ec53021_3195_1_870 ec53021_3195_1_853

@[reducible] noncomputable def ec53021_3195_1_1256 :
    Nat :=
  Nat.add ec53021_3195_1_742 ec53021_3195_1_983

@[reducible] noncomputable def ec53021_3195_1_1262 :
    Nat :=
  ec53021_3195_1_27 ec53021_3195_1_1241

@[reducible] noncomputable def ec53021_3195_1_1263 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1240

@[reducible] noncomputable def ec53021_3195_1_1268 :
    Nat :=
  ec53021_3195_1_13 ec53021_3195_1_1256

@[reducible] noncomputable def ec53021_3195_1_1269 :
    Nat :=
  ec53021_3195_1_6 ec53021_3195_1_1252

@[reducible] noncomputable def ec53021_3195_1_1271 :
    Nat :=
  Nat.add ec53021_3195_1_920 ec53021_3195_1_847

@[reducible] noncomputable def ec53021_3195_1_1272 :
    Nat :=
  Nat.add ec53021_3195_1_826 ec53021_3195_1_955

@[reducible] noncomputable def ec53021_3195_1_1278 :
    Nat :=
  Nat.add ec53021_3195_1_767 ec53021_3195_1_1026

@[reducible] noncomputable def ec53021_3195_1_1279 :
    Nat :=
  Nat.add ec53021_3195_1_810 ec53021_3195_1_994

@[reducible] noncomputable def ec53021_3195_1_1280 :
    Nat :=
  Nat.add ec53021_3195_1_751 ec53021_3195_1_1028

@[reducible] noncomputable def ec53021_3195_1_1282 :
    Nat :=
  Nat.add ec53021_3195_1_981 ec53021_3195_1_820

@[reducible] noncomputable def ec53021_3195_1_1283 :
    Nat :=
  Nat.add ec53021_3195_1_1100 ec53021_3195_1_675

@[reducible] noncomputable def ec53021_3195_1_1284 :
    Nat :=
  ec53021_3195_1_45 ec53021_3195_1_1271

@[reducible] noncomputable def ec53021_3195_1_1285 :
    Nat :=
  Nat.add ec53021_3195_1_851 ec53021_3195_1_978

@[reducible] noncomputable def ec53021_3195_1_1287 :
    Nat :=
  Nat.add ec53021_3195_1_885 ec53021_3195_1_953

@[reducible] noncomputable def ec53021_3195_1_1288 :
    Nat :=
  Nat.add ec53021_3195_1_939 ec53021_3195_1_901

@[reducible] noncomputable def ec53021_3195_1_1289 :
    Nat :=
  Nat.add ec53021_3195_1_954 ec53021_3195_1_890

theorem ec53021_3195_1_1293 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1204 P) ec53021_3195_1_113 ec53021_3195_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1204 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3195_1_113) (Nat.mul n ec53021_3195_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1210 P ec53021_3195_1_113 ec53021_3195_1_224

@[reducible] noncomputable def ec53021_3195_1_1294 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1349)) ec53021_3195_1_1278

@[reducible] noncomputable def ec53021_3195_1_1295 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1649)) ec53021_3195_1_1280

@[reducible] noncomputable def ec53021_3195_1_1297 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1282

@[reducible] noncomputable def ec53021_3195_1_1299 :
    Nat :=
  Nat.add ec53021_3195_1_986 ec53021_3195_1_873

@[reducible] noncomputable def ec53021_3195_1_1301 :
    Nat :=
  ec53021_3195_1_13 ec53021_3195_1_1287

@[reducible] noncomputable def ec53021_3195_1_1302 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1289

@[reducible] noncomputable def ec53021_3195_1_1303 :
    Nat :=
  ec53021_3195_1_27 ec53021_3195_1_1288

@[reducible] noncomputable def ec53021_3195_1_1305 :
    Nat :=
  Nat.add ec53021_3195_1_840 ec53021_3195_1_1024

@[reducible] noncomputable def ec53021_3195_1_1306 :
    Nat :=
  Nat.add ec53021_3195_1_905 ec53021_3195_1_976

@[reducible] noncomputable def ec53021_3195_1_1307 :
    Nat :=
  ec53021_3195_1_13 ec53021_3195_1_1299

@[reducible] noncomputable def ec53021_3195_1_1311 :
    Nat :=
  Nat.add ec53021_3195_1_1033 ec53021_3195_1_882

@[reducible] noncomputable def ec53021_3195_1_1313 :
    Nat :=
  Nat.add ec53021_3195_1_929 ec53021_3195_1_990

@[reducible] noncomputable def ec53021_3195_1_1314 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1305

@[reducible] noncomputable def ec53021_3195_1_1316 :
    Nat :=
  Nat.add ec53021_3195_1_1030 ec53021_3195_1_903

theorem ec53021_3195_1_1317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P) ec53021_3195_1_241 (ec53021_3195_1_1274 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P)

theorem ec53021_3195_1_1319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2224200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2224200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2224200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P)

@[reducible] noncomputable def ec53021_3195_1_1321 :
    Nat :=
  Nat.add ec53021_3195_1_747 ec53021_3195_1_1132

theorem ec53021_3195_1_1322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2224200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2224200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2224200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_241 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P)

theorem ec53021_3195_1_1323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2224200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2224200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2224200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_241 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P)

@[reducible] noncomputable def ec53021_3195_1_1325 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1313

theorem ec53021_3195_1_1326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1320 P)

theorem ec53021_3195_1_1327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1320 P)

@[reducible] noncomputable def ec53021_3195_1_1328 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1311

theorem ec53021_3195_1_1329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1320 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1320 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1320 P)

theorem ec53021_3195_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1320 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1320 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1320 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1320 P)

theorem ec53021_3195_1_1331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1320 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1320 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1320 P)

@[reducible] noncomputable def ec53021_3195_1_1335 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1316

@[reducible] noncomputable def ec53021_3195_1_1337 :
    Nat :=
  Nat.add ec53021_3195_1_952 ec53021_3195_1_1039

@[reducible] noncomputable def ec53021_3195_1_1338 :
    Nat :=
  Nat.add ec53021_3195_1_1022 ec53021_3195_1_960

@[reducible] noncomputable def ec53021_3195_1_1340 :
    Nat :=
  Nat.add ec53021_3195_1_780 ec53021_3195_1_1161

@[reducible] noncomputable def ec53021_3195_1_1341 :
    Nat :=
  Nat.add ec53021_3195_1_1037 ec53021_3195_1_982

@[reducible] noncomputable def ec53021_3195_1_1342 :
    Nat :=
  Nat.add ec53021_3195_1_776 ec53021_3195_1_1164

@[reducible] noncomputable def ec53021_3195_1_1344 :
    Nat :=
  ec53021_3195_1_45 ec53021_3195_1_1338

@[reducible] noncomputable def ec53021_3195_1_1346 :
    Nat :=
  ec53021_3195_1_27 ec53021_3195_1_1341

@[reducible] noncomputable def ec53021_3195_1_1353 :
    Nat :=
  Nat.add ec53021_3195_1_1250 ec53021_3195_1_722

@[reducible] noncomputable def ec53021_3195_1_1359 :
    Nat :=
  ec53021_3195_1_13 ec53021_3195_1_1353

theorem ec53021_3195_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_807 P) ec53021_3195_1_79 (ec53021_3195_1_586 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_918 P ec53021_3195_1_79 (ec53021_3195_1_75 P) (ec53021_3195_1_586 P) (ec53021_3195_1_916 P)

theorem ec53021_3195_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30376200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30376200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30376200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_260 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P)

theorem ec53021_3195_1_1370 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P) ec53021_3195_1_260 (ec53021_3195_1_1354 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P)

theorem ec53021_3195_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30376200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30376200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30376200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_260 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P)

theorem ec53021_3195_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30376200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30376200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30376200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P)

theorem ec53021_3195_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1373 P)

theorem ec53021_3195_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1373 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1373 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1373 P)

theorem ec53021_3195_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1373 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1373 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1373 P)

theorem ec53021_3195_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1373 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1373 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1373 P)

theorem ec53021_3195_1_1379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1373 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1373 P)

theorem ec53021_3195_1_1385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P) ec53021_3195_1_37 ec53021_3195_1_326 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35443716) ec53021_3195_1_65 (ec53021_3195_1_852 P) ec53021_3195_1_37 (ec53021_3195_1_579 P) ec53021_3195_1_326 (ec53021_3195_1_948 P)

@[reducible] noncomputable def ec53021_3195_1_1387 :
    Nat :=
  Nat.add ec53021_3195_1_1272 ec53021_3195_1_921

@[reducible] noncomputable def ec53021_3195_1_1393 :
    Nat :=
  Nat.add ec53021_3195_1_1233 ec53021_3195_1_1042

theorem ec53021_3195_1_1396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P) ec53021_3195_1_135 (ec53021_3195_1_1374 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P)

theorem ec53021_3195_1_1397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 194711389184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 194711389184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 194711389184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_135 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P)

@[reducible] noncomputable def ec53021_3195_1_1398 :
    Nat :=
  ec53021_3195_1_45 ec53021_3195_1_1387

theorem ec53021_3195_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 194711389184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 194711389184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 194711389184) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P)

theorem ec53021_3195_1_1401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 194711389184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 194711389184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 194711389184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_135 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P)

theorem ec53021_3195_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1400 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1400 P)

theorem ec53021_3195_1_1403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1400 P)

@[reducible] noncomputable def ec53021_3195_1_1405 :
    Nat :=
  Nat.add ec53021_3195_1_1306 ec53021_3195_1_883

theorem ec53021_3195_1_1406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1400 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1400 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1400 P)

@[reducible] noncomputable def ec53021_3195_1_1407 :
    Nat :=
  Nat.add ec53021_3195_1_1285 ec53021_3195_1_924

theorem ec53021_3195_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1400 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1400 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1400 P)

@[reducible] noncomputable def ec53021_3195_1_1411 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1405

@[reducible] noncomputable def ec53021_3195_1_1412 :
    Nat :=
  ec53021_3195_1_27 ec53021_3195_1_1407

theorem ec53021_3195_1_1417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95139456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95139456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95139456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_239 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P)

theorem ec53021_3195_1_1418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95139456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95139456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95139456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P)

theorem ec53021_3195_1_1419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95139456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95139456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95139456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_239 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P)

theorem ec53021_3195_1_1420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P) ec53021_3195_1_239 (ec53021_3195_1_1388 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P)

@[reducible] noncomputable def ec53021_3195_1_1422 :
    Nat :=
  Nat.add ec53021_3195_1_1199 ec53021_3195_1_1163

theorem ec53021_3195_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1421 P)

theorem ec53021_3195_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1421 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1421 P)

theorem ec53021_3195_1_1426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1421 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1421 P)

@[reducible] noncomputable def ec53021_3195_1_1427 :
    Nat :=
  Nat.add ec53021_3195_1_869 ec53021_3195_1_1337

theorem ec53021_3195_1_1428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1421 P)

theorem ec53021_3195_1_1430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1421 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1421 P)

@[reducible] noncomputable def ec53021_3195_1_1432 :
    Nat :=
  ec53021_3195_1_51 ec53021_3195_1_1427

@[reducible] noncomputable def ec53021_3195_1_1433 :
    Nat :=
  Nat.add ec53021_3195_1_1222 ec53021_3195_1_1170

theorem ec53021_3195_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1400 P) ec53021_3195_1_113 ec53021_3195_1_262 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1400 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3195_1_113) (Nat.mul n ec53021_3195_1_262) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1402 P ec53021_3195_1_113 ec53021_3195_1_262

theorem ec53021_3195_1_1448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_113) ec53021_3195_1_308 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1421 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3195_1_113)) (Nat.mul n ec53021_3195_1_308) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1428 P ec53021_3195_1_113 ec53021_3195_1_308

theorem ec53021_3195_1_1452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P) ec53021_3195_1_73 (ec53021_3195_1_834 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1088 P ec53021_3195_1_73 (ec53021_3195_1_75 P) (ec53021_3195_1_834 P) (ec53021_3195_1_1094 P)

theorem ec53021_3195_1_1454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P) ec53021_3195_1_83 (ec53021_3195_1_836 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1104 P ec53021_3195_1_83 (ec53021_3195_1_75 P) (ec53021_3195_1_836 P) (ec53021_3195_1_1093 P)

@[reducible] noncomputable def ec53021_3195_1_1456 :
    Nat :=
  Nat.add ec53021_3195_1_1314 ec53021_3195_1_1172

theorem ec53021_3195_1_1459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P) ec53021_3195_1_5 (ec53021_3195_1_682 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec53021_3195_1_100 (ec53021_3195_1_1029 P) ec53021_3195_1_5 (ec53021_3195_1_541 P) (ec53021_3195_1_682 P) (ec53021_3195_1_1112 P)

@[reducible] noncomputable def ec53021_3195_1_1460 :
    Nat :=
  Nat.add ec53021_3195_1_1223 ec53021_3195_1_1321

theorem ec53021_3195_1_1462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_144 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)

theorem ec53021_3195_1_1464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_144 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)

theorem ec53021_3195_1_1466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)

theorem ec53021_3195_1_1467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)

theorem ec53021_3195_1_1469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_155 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)

theorem ec53021_3195_1_1470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)

theorem ec53021_3195_1_1471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)

theorem ec53021_3195_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_155 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)

theorem ec53021_3195_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1468 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1468 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1468 P r)

theorem ec53021_3195_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1473 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1473 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1473 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1473 P r)

@[reducible] noncomputable def ec53021_3195_1_1480 :
    Nat :=
  Nat.add ec53021_3195_1_1328 ec53021_3195_1_1230

@[reducible] noncomputable def ec53021_3195_1_1484 :
    Nat :=
  Nat.add ec53021_3195_1_1225 ec53021_3195_1_1342

theorem ec53021_3195_1_1486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_807 P) ec53021_3195_1_43 ec53021_3195_1_333 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_918 P ec53021_3195_1_43 (ec53021_3195_1_138 P) ec53021_3195_1_333 (ec53021_3195_1_1364 P)

@[reducible] noncomputable def ec53021_3195_1_1487 :
    Nat :=
  Nat.add ec53021_3195_1_1262 ec53021_3195_1_1340

@[reducible] noncomputable def ec53021_3195_1_1489 :
    Nat :=
  Nat.add ec53021_3195_1_1307 ec53021_3195_1_1301

theorem ec53021_3195_1_1492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_1069 P) ec53021_3195_1_79 (ec53021_3195_1_586 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1145 P ec53021_3195_1_79 ec53021_3195_1_657 (ec53021_3195_1_586 P) (ec53021_3195_1_1149 P)

@[reducible] noncomputable def ec53021_3195_1_1493 :
    Nat :=
  Nat.add ec53021_3195_1_1297 ec53021_3195_1_1325

@[reducible] noncomputable def ec53021_3195_1_1498 :
    Nat :=
  Nat.add ec53021_3195_1_1346 ec53021_3195_1_1294

@[reducible] noncomputable def ec53021_3195_1_1501 :
    Nat :=
  Nat.add ec53021_3195_1_1268 ec53021_3195_1_1359

@[reducible] noncomputable def ec53021_3195_1_1502 :
    Nat :=
  Nat.add ec53021_3195_1_1083 ec53021_3195_1_1422

theorem ec53021_3195_1_1507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P) ec53021_3195_1_41 ec53021_3195_1_323 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 756134916) ec53021_3195_1_89 (ec53021_3195_1_1147 P) ec53021_3195_1_41 (ec53021_3195_1_996 P) ec53021_3195_1_323 (ec53021_3195_1_1195 P)

theorem ec53021_3195_1_1508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P) ec53021_3195_1_67 (ec53021_3195_1_814 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1205 P ec53021_3195_1_67 (ec53021_3195_1_570 P) (ec53021_3195_1_814 P) (ec53021_3195_1_1206 P)

@[reducible] noncomputable def ec53021_3195_1_1510 :
    Nat :=
  Nat.add ec53021_3195_1_1202 ec53021_3195_1_1411

theorem ec53021_3195_1_1511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P) ec53021_3195_1_69 (ec53021_3195_1_848 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1212 P ec53021_3195_1_69 (ec53021_3195_1_541 P) (ec53021_3195_1_848 P) (ec53021_3195_1_1221 P)

@[reducible] noncomputable def ec53021_3195_1_1514 :
    Nat :=
  Nat.add ec53021_3195_1_1231 ec53021_3195_1_1432

theorem ec53021_3195_1_1515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P) ec53021_3195_1_87 (ec53021_3195_1_875 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1238 P ec53021_3195_1_87 (ec53021_3195_1_570 P) (ec53021_3195_1_875 P) (ec53021_3195_1_1239 P)

@[reducible] noncomputable def ec53021_3195_1_1518 :
    Nat :=
  Nat.add ec53021_3195_1_1303 ec53021_3195_1_1412

@[reducible] noncomputable def ec53021_3195_1_1519 :
    Nat :=
  Nat.add ec53021_3195_1_1269 ec53021_3195_1_1433

@[reducible] noncomputable def ec53021_3195_1_1524 :
    Nat :=
  Nat.add ec53021_3195_1_1398 ec53021_3195_1_1344

theorem ec53021_3195_1_1535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3021024) ec53021_3195_1_151 (ec53021_3195_1_992 P) ec53021_3195_1_39 ec53021_3195_1_361 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1088 P ec53021_3195_1_39 (ec53021_3195_1_560 P) ec53021_3195_1_361 (ec53021_3195_1_1452 P)

theorem ec53021_3195_1_1536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 167124) ec53021_3195_1_129 (ec53021_3195_1_995 P) ec53021_3195_1_48 ec53021_3195_1_354 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1104 P ec53021_3195_1_48 (ec53021_3195_1_570 P) ec53021_3195_1_354 (ec53021_3195_1_1454 P)

@[reducible] noncomputable def ec53021_3195_1_1541 :
    Nat :=
  Nat.add ec53021_3195_1_1246 ec53021_3195_1_1489

@[reducible] noncomputable def ec53021_3195_1_1542 :
    Nat :=
  Nat.add ec53021_3195_1_1335 ec53021_3195_1_1456

@[reducible] noncomputable def ec53021_3195_1_1545 :
    Nat :=
  Nat.add ec53021_3195_1_1302 ec53021_3195_1_1480

@[reducible] noncomputable def ec53021_3195_1_1546 :
    Nat :=
  Nat.add ec53021_3195_1_1263 ec53021_3195_1_1493

theorem ec53021_3195_1_1548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec53021_3195_1_161 (ec53021_3195_1_1069 P) ec53021_3195_1_43 ec53021_3195_1_333 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1145 P ec53021_3195_1_43 (ec53021_3195_1_138 P) ec53021_3195_1_333 (ec53021_3195_1_1492 P)

@[reducible] noncomputable def ec53021_3195_1_1550 :
    Nat :=
  Nat.add ec53021_3195_1_1224 ec53021_3195_1_1501

theorem ec53021_3195_1_1551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P) ec53021_3195_1_140 ec53021_3195_1_1019 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1319 P ec53021_3195_1_140 (ec53021_3195_1_628 P) ec53021_3195_1_1019 (ec53021_3195_1_1317 P)

@[reducible] noncomputable def ec53021_3195_1_1555 :
    Nat :=
  Nat.add ec53021_3195_1_1295 ec53021_3195_1_1510

@[reducible] noncomputable def ec53021_3195_1_1557 :
    Nat :=
  Nat.add ec53021_3195_1_1181 ec53021_3195_1_1518

theorem ec53021_3195_1_1567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P) ec53021_3195_1_24 ec53021_3195_1_291 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1205 P ec53021_3195_1_24 (ec53021_3195_1_541 P) ec53021_3195_1_291 (ec53021_3195_1_1508 P)

@[reducible] noncomputable def ec53021_3195_1_1568 :
    Nat :=
  Nat.add ec53021_3195_1_1283 ec53021_3195_1_1519

theorem ec53021_3195_1_1574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35443720) ec53021_3195_1_146 (ec53021_3195_1_1151 P) ec53021_3195_1_28 ec53021_3195_1_330 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1212 P ec53021_3195_1_28 (ec53021_3195_1_579 P) ec53021_3195_1_330 (ec53021_3195_1_1511 P)

@[reducible] noncomputable def ec53021_3195_1_1576 :
    Nat :=
  Nat.add ec53021_3195_1_1284 ec53021_3195_1_1524

@[reducible] noncomputable def ec53021_3195_1_1577 :
    Nat :=
  Nat.add ec53021_3195_1_1393 ec53021_3195_1_1502

theorem ec53021_3195_1_1581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 156884) ec53021_3195_1_126 (ec53021_3195_1_1171 P) ec53021_3195_1_32 ec53021_3195_1_357 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1238 P ec53021_3195_1_32 (ec53021_3195_1_628 P) ec53021_3195_1_357 (ec53021_3195_1_1515 P)

theorem ec53021_3195_1_1583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245368988) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245368988) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245368988) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)

theorem ec53021_3195_1_1584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245368988) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245368988) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245368988) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_623 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)

theorem ec53021_3195_1_1585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245368988) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245368988) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245368988) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_623 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)

theorem ec53021_3195_1_1587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_623 (ec53021_3195_1_1569 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)

theorem ec53021_3195_1_1588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1586 P)

theorem ec53021_3195_1_1589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1586 P)

theorem ec53021_3195_1_1590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1586 P)

theorem ec53021_3195_1_1591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1586 P)

theorem ec53021_3195_1_1592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1586 P)

theorem ec53021_3195_1_1593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1586 P)

theorem ec53021_3195_1_1594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_1586 P)

theorem ec53021_3195_1_1595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1586 P)

theorem ec53021_3195_1_1597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P) ec53021_3195_1_124 (ec53021_3195_1_1264 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1372 P ec53021_3195_1_124 ec53021_3195_1_549 (ec53021_3195_1_1264 P) (ec53021_3195_1_1370 P)

theorem ec53021_3195_1_1600 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_270 (nat_lit 1)) :=
  ec53021_3195_1_1052 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53021_3195_1_1559

theorem ec53021_3195_1_1604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_288 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)

theorem ec53021_3195_1_1607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1605 P r)

theorem ec53021_3195_1_1611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1605 P r)

theorem ec53021_3195_1_1614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P) ec53021_3195_1_60 (ec53021_3195_1_1160 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1399 P ec53021_3195_1_60 (ec53021_3195_1_996 P) (ec53021_3195_1_1160 P) (ec53021_3195_1_1396 P)

theorem ec53021_3195_1_1617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) ec53021_3195_1_549 ec53021_3195_1_698 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3195_1_549) (Nat.mul n ec53021_3195_1_698) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1592 P ec53021_3195_1_549 ec53021_3195_1_698

theorem ec53021_3195_1_1619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10214441984) ec53021_3195_1_168 (ec53021_3195_1_1137 P)) ec53021_3195_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_168 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1200 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10214441984)) (ec53021_3195_1_1567 P)

theorem ec53021_3195_1_1623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P) ec53021_3195_1_158 (ec53021_3195_1_1333 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1418 P ec53021_3195_1_158 (ec53021_3195_1_560 P) (ec53021_3195_1_1333 P) (ec53021_3195_1_1420 P)

theorem ec53021_3195_1_1624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_638 (ec53021_3195_1_1615 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)

theorem ec53021_3195_1_1625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17160236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17160236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17160236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)

theorem ec53021_3195_1_1627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17160236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17160236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17160236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_638 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)

@[reducible] noncomputable def ec53021_3195_1_1628 :
    Nat :=
  Nat.add ec53021_3195_1_1498 ec53021_3195_1_1514

theorem ec53021_3195_1_1629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17160236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17160236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17160236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_638 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)

theorem ec53021_3195_1_1630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1626 P)

theorem ec53021_3195_1_1631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_1626 P)

theorem ec53021_3195_1_1632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1626 P)

theorem ec53021_3195_1_1633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1626 P)

theorem ec53021_3195_1_1634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1626 P)

theorem ec53021_3195_1_1635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1626 P)

theorem ec53021_3195_1_1636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1626 P)

theorem ec53021_3195_1_1637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1626 P)

theorem ec53021_3195_1_1638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1626 P)

theorem ec53021_3195_1_1639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P) ec53021_3195_1_72 ec53021_3195_1_593 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1319 P ec53021_3195_1_72 ec53021_3195_1_549 ec53021_3195_1_593 (ec53021_3195_1_1551 P)

theorem ec53021_3195_1_1640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14229188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14229188) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)

theorem ec53021_3195_1_1642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14229188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14229188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_652 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)

theorem ec53021_3195_1_1643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14229188) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14229188) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14229188) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_652 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)

theorem ec53021_3195_1_1644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_652 (ec53021_3195_1_1618 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)

theorem ec53021_3195_1_1645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1641 P)

theorem ec53021_3195_1_1646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53021_3195_1_1641 P)

theorem ec53021_3195_1_1647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3195_1_1641 P)

theorem ec53021_3195_1_1648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1641 P)

theorem ec53021_3195_1_1649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1641 P)

theorem ec53021_3195_1_1650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1641 P)

theorem ec53021_3195_1_1651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1641 P)

theorem ec53021_3195_1_1652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1641 P)

theorem ec53021_3195_1_1653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908790800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908790800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908790800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_544 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)

theorem ec53021_3195_1_1655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908790800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908790800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908790800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_544 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)

theorem ec53021_3195_1_1656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669908790800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669908790800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669908790800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)

theorem ec53021_3195_1_1657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_544 (ec53021_3195_1_1622 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)

theorem ec53021_3195_1_1658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53021_3195_1_1654 P)

theorem ec53021_3195_1_1659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53021_3195_1_1654 P)

theorem ec53021_3195_1_1660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1654 P)

theorem ec53021_3195_1_1661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1654 P)

theorem ec53021_3195_1_1662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1654 P)

theorem ec53021_3195_1_1663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53021_3195_1_1654 P)

theorem ec53021_3195_1_1664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53021_3195_1_1654 P)

theorem ec53021_3195_1_1665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1654 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53021_3195_1_1654 P)

@[reducible] noncomputable def ec53021_3195_1_1667 :
    Nat :=
  Nat.add ec53021_3195_1_1460 ec53021_3195_1_1546

@[reducible] noncomputable def ec53021_3195_1_1668 :
    Nat :=
  Nat.add ec53021_3195_1_1484 ec53021_3195_1_1542

@[reducible] noncomputable def ec53021_3195_1_1670 :
    Nat :=
  Nat.add ec53021_3195_1_1487 ec53021_3195_1_1545

theorem ec53021_3195_1_1672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (ec53021_3195_1_75 P) ec53021_3195_1_843 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec53021_3195_1_75 P)) (Nat.mul n ec53021_3195_1_843) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1637 P (ec53021_3195_1_75 P) ec53021_3195_1_843

theorem ec53021_3195_1_1674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) ec53021_3195_1_549 ec53021_3195_1_728 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3195_1_549) (Nat.mul n ec53021_3195_1_728) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1637 P ec53021_3195_1_549 ec53021_3195_1_728

theorem ec53021_3195_1_1675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) ec53021_3195_1_549 ec53021_3195_1_723 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53021_3195_1_549) (Nat.mul n ec53021_3195_1_723) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1651 P ec53021_3195_1_549 ec53021_3195_1_723

theorem ec53021_3195_1_1695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) ec53021_3195_1_81 (ec53021_3195_1_1259 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1471 P r ec53021_3195_1_81 (ec53021_3195_1_1232 P r) (ec53021_3195_1_1259 P r) (ec53021_3195_1_1466 P r)

theorem ec53021_3195_1_1699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P) ec53021_3195_1_0 ec53021_3195_1_295 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1319 P ec53021_3195_1_0 ec53021_3195_1_208 ec53021_3195_1_295 (ec53021_3195_1_1639 P)

@[reducible] noncomputable def ec53021_3195_1_1700 :
    Nat :=
  Nat.add ec53021_3195_1_1550 ec53021_3195_1_1541

theorem ec53021_3195_1_1701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P) ec53021_3195_1_78 ec53021_3195_1_594 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1372 P ec53021_3195_1_78 (ec53021_3195_1_1017 P) ec53021_3195_1_594 (ec53021_3195_1_1597 P)

theorem ec53021_3195_1_1705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P) ec53021_3195_1_3 ec53021_3195_1_338 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1399 P ec53021_3195_1_3 (ec53021_3195_1_1017 P) ec53021_3195_1_338 (ec53021_3195_1_1614 P)

@[reducible] noncomputable def ec53021_3195_1_1707 :
    Nat :=
  Nat.add ec53021_3195_1_1576 ec53021_3195_1_1555

theorem ec53021_3195_1_1708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2224200) ec53021_3195_1_241 (ec53021_3195_1_1274 P)) ec53021_3195_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_241 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1322 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2224200)) (ec53021_3195_1_1699 P)

theorem ec53021_3195_1_1709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P) ec53021_3195_1_64 (ec53021_3195_1_1165 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1418 P ec53021_3195_1_64 (ec53021_3195_1_628 P) (ec53021_3195_1_1165 P) (ec53021_3195_1_1623 P)

theorem ec53021_3195_1_1726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P) ec53021_3195_1_33 ec53021_3195_1_303 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1372 P ec53021_3195_1_33 ec53021_3195_1_208 ec53021_3195_1_303 (ec53021_3195_1_1701 P)

theorem ec53021_3195_1_1737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53021_3195_1_1731 P r)

theorem ec53021_3195_1_1738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1731 P r) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1731 P r) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1731 P r)

@[reducible] noncomputable def ec53021_3195_1_1742 :
    Nat :=
  Nat.add ec53021_3195_1_1557 ec53021_3195_1_1628

theorem ec53021_3195_1_1743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 194711389184) ec53021_3195_1_135 (ec53021_3195_1_1374 P)) ec53021_3195_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_135 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1397 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 194711389184)) (ec53021_3195_1_1705 P)

theorem ec53021_3195_1_1744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) ec53021_3195_1_20 (ec53021_3195_1_1016 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1471 P r ec53021_3195_1_20 (ec53021_3195_1_595 P) (ec53021_3195_1_1016 P r) (ec53021_3195_1_1695 P r)

theorem ec53021_3195_1_1751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30376200) ec53021_3195_1_260 (ec53021_3195_1_1354 P)) ec53021_3195_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_260 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1371 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30376200)) (ec53021_3195_1_1726 P)

theorem ec53021_3195_1_1752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P) ec53021_3195_1_19 ec53021_3195_1_304 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1418 P ec53021_3195_1_19 (ec53021_3195_1_1017 P) ec53021_3195_1_304 (ec53021_3195_1_1709 P)

theorem ec53021_3195_1_1756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95139456) ec53021_3195_1_239 (ec53021_3195_1_1388 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_239 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1419 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95139456)) (ec53021_3195_1_1752 P)

theorem ec53021_3195_1_1757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_587 (ec53021_3195_1_1543 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_587 ec53021_3195_1_657 (ec53021_3195_1_1543 P) (ec53021_3195_1_1587 P)

theorem ec53021_3195_1_1758 :
    @LT.lt.{0} Real Real.instLT ec53021_3195_1_592 ec53021_3195_1_201 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53021_3195_1_94 ec53021_3195_1_833 (Nat.add ec53021_3195_1_335 ec53021_3195_1_247) ec53021_3195_1_592 ec53021_3195_1_201 (Nat.mul (nat_lit 10) ec53021_3195_1_273) (Nat.mul (nat_lit 7) ec53021_3195_1_165) (ec53021_3195_1_922 ec53021_3195_1_549 ec53021_3195_1_273 (nat_lit 10) (ec53021_3195_1_915 ec53021_3195_1_47 ec53021_3195_1_549 ec53021_3195_1_344 ec53021_3195_1_911)) (ec53021_3195_1_936 ec53021_3195_1_113 ec53021_3195_1_165 (nat_lit 7) (ec53021_3195_1_914 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53021_3195_1_1367)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3195_1_919 ec53021_3195_1_591 ec53021_3195_1_199 ec53021_3195_1_335 ec53021_3195_1_247 (ec53021_3195_1_936 ec53021_3195_1_549 ec53021_3195_1_269 (nat_lit 100) (ec53021_3195_1_914 ec53021_3195_1_47 ec53021_3195_1_549 ec53021_3195_1_344 ec53021_3195_1_911)) (ec53021_3195_1_922 ec53021_3195_1_113 ec53021_3195_1_164 (nat_lit 70) (ec53021_3195_1_915 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53021_3195_1_1367)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

theorem ec53021_3195_1_1761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_618 (ec53021_3195_1_1582 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_618 (ec53021_3195_1_570 P) (ec53021_3195_1_1582 P) (ec53021_3195_1_1624 P)

theorem ec53021_3195_1_1762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_619 (ec53021_3195_1_1596 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_619 (ec53021_3195_1_570 P) (ec53021_3195_1_1596 P) (ec53021_3195_1_1644 P)

theorem ec53021_3195_1_1763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_996 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_544 ec53021_3195_1_531) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1653 P ec53021_3195_1_531 (ec53021_3195_1_996 P) (ec53021_3195_1_1580 P) (ec53021_3195_1_1657 P)

theorem ec53021_3195_1_1764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_531 (ec53021_3195_1_1580 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1656 P ec53021_3195_1_531 (ec53021_3195_1_996 P) (ec53021_3195_1_1580 P) (ec53021_3195_1_1657 P)

theorem ec53021_3195_1_1777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) (ec53021_3195_1_75 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_623 ec53021_3195_1_547) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1584 P ec53021_3195_1_547 (ec53021_3195_1_75 P) (ec53021_3195_1_1526 P) (ec53021_3195_1_1757 P)

theorem ec53021_3195_1_1778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_547 (ec53021_3195_1_1526 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_547 (ec53021_3195_1_75 P) (ec53021_3195_1_1526 P) (ec53021_3195_1_1757 P)

theorem ec53021_3195_1_1783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_571 (ec53021_3195_1_1560 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_571 ec53021_3195_1_56 (ec53021_3195_1_1560 P) (ec53021_3195_1_1761 P)

theorem ec53021_3195_1_1784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_576 (ec53021_3195_1_1570 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_576 ec53021_3195_1_56 (ec53021_3195_1_1570 P) (ec53021_3195_1_1762 P)

theorem ec53021_3195_1_1785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_509 (ec53021_3195_1_1540 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1656 P ec53021_3195_1_509 (ec53021_3195_1_1038 P) (ec53021_3195_1_1540 P) (ec53021_3195_1_1764 P)

theorem ec53021_3195_1_1787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_518 (ec53021_3195_1_1499 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_518 (ec53021_3195_1_570 P) (ec53021_3195_1_1499 P) (ec53021_3195_1_1778 P)

theorem ec53021_3195_1_1791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_556 (ec53021_3195_1_1553 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_556 ec53021_3195_1_53 (ec53021_3195_1_1553 P) (ec53021_3195_1_1783 P)

theorem ec53021_3195_1_1792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_452 (ec53021_3195_1_1516 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1656 P ec53021_3195_1_452 (ec53021_3195_1_575 P) (ec53021_3195_1_1516 P) (ec53021_3195_1_1785 P)

theorem ec53021_3195_1_1793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_494 (ec53021_3195_1_1465 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_494 ec53021_3195_1_55 (ec53021_3195_1_1465 P) (ec53021_3195_1_1787 P)

theorem ec53021_3195_1_1795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_553 (ec53021_3195_1_1549 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_553 (ec53021_3195_1_560 P) (ec53021_3195_1_1549 P) (ec53021_3195_1_1784 P)

theorem ec53021_3195_1_1800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_473 (ec53021_3195_1_1441 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_473 (ec53021_3195_1_138 P) (ec53021_3195_1_1441 P) (ec53021_3195_1_1793 P)

theorem ec53021_3195_1_1801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_433 (ec53021_3195_1_1491 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1656 P ec53021_3195_1_433 (ec53021_3195_1_633 P) (ec53021_3195_1_1491 P) (ec53021_3195_1_1792 P)

theorem ec53021_3195_1_1802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_516 (ec53021_3195_1_1527 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_516 (ec53021_3195_1_560 P) (ec53021_3195_1_1527 P) (ec53021_3195_1_1791 P)

theorem ec53021_3195_1_1804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_514 (ec53021_3195_1_1530 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_514 ec53021_3195_1_53 (ec53021_3195_1_1530 P) (ec53021_3195_1_1795 P)

theorem ec53021_3195_1_1805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_440 (ec53021_3195_1_1390 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_440 ec53021_3195_1_56 (ec53021_3195_1_1390 P) (ec53021_3195_1_1800 P)

theorem ec53021_3195_1_1806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_360 (ec53021_3195_1_1382 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1656 P ec53021_3195_1_360 (ec53021_3195_1_964 P) (ec53021_3195_1_1382 P) (ec53021_3195_1_1801 P)

theorem ec53021_3195_1_1808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_492 (ec53021_3195_1_1513 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_492 ec53021_3195_1_54 (ec53021_3195_1_1513 P) (ec53021_3195_1_1802 P)

theorem ec53021_3195_1_1809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_508 (ec53021_3195_1_1517 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_508 ec53021_3195_1_54 (ec53021_3195_1_1517 P) (ec53021_3195_1_1804 P)

theorem ec53021_3195_1_1811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_294 (ec53021_3195_1_1324 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_294 (ec53021_3195_1_560 P) (ec53021_3195_1_1324 P) (ec53021_3195_1_1805 P)

theorem ec53021_3195_1_1815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_238 (ec53021_3195_1_1312 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1656 P ec53021_3195_1_238 ec53021_3195_1_549 (ec53021_3195_1_1312 P) (ec53021_3195_1_1806 P)

theorem ec53021_3195_1_1816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_228 (ec53021_3195_1_1260 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_228 ec53021_3195_1_53 (ec53021_3195_1_1260 P) (ec53021_3195_1_1811 P)

theorem ec53021_3195_1_1817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_478 (ec53021_3195_1_1483 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_478 ec53021_3195_1_657 (ec53021_3195_1_1483 P) (ec53021_3195_1_1808 P)

theorem ec53021_3195_1_1820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_469 (ec53021_3195_1_1488 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_469 (ec53021_3195_1_628 P) (ec53021_3195_1_1488 P) (ec53021_3195_1_1809 P)

theorem ec53021_3195_1_1821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_139 (ec53021_3195_1_1143 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1656 P ec53021_3195_1_139 (ec53021_3195_1_536 P) (ec53021_3195_1_1143 P) (ec53021_3195_1_1815 P)

theorem ec53021_3195_1_1822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_130 ec53021_3195_1_974 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_130 (ec53021_3195_1_628 P) ec53021_3195_1_974 (ec53021_3195_1_1816 P)

theorem ec53021_3195_1_1823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_424 (ec53021_3195_1_1355 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_424 (ec53021_3195_1_988 P) (ec53021_3195_1_1355 P) (ec53021_3195_1_1817 P)

theorem ec53021_3195_1_1824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_382 (ec53021_3195_1_1363 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_382 (ec53021_3195_1_1017 P) (ec53021_3195_1_1363 P) (ec53021_3195_1_1820 P)

theorem ec53021_3195_1_1826 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_84 ec53021_3195_1_822 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_84 ec53021_3195_1_54 ec53021_3195_1_822 (ec53021_3195_1_1822 P)

theorem ec53021_3195_1_1828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_61 (ec53021_3195_1_841 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1656 P ec53021_3195_1_61 (ec53021_3195_1_535 P) (ec53021_3195_1_841 P) (ec53021_3195_1_1821 P)

theorem ec53021_3195_1_1829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_362 (ec53021_3195_1_1318 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_362 (ec53021_3195_1_75 P) (ec53021_3195_1_1318 P) (ec53021_3195_1_1823 P)

theorem ec53021_3195_1_1830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) (ec53021_3195_1_75 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_638 ec53021_3195_1_362) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1629 P ec53021_3195_1_362 (ec53021_3195_1_75 P) (ec53021_3195_1_1318 P) (ec53021_3195_1_1823 P)

theorem ec53021_3195_1_1831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_623 ec53021_3195_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1585 P ec53021_3195_1_34 ec53021_3195_1_549 ec53021_3195_1_363 (ec53021_3195_1_1826 P)

theorem ec53021_3195_1_1832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) ec53021_3195_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_623 ec53021_3195_1_34) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1584 P ec53021_3195_1_34 ec53021_3195_1_549 ec53021_3195_1_363 (ec53021_3195_1_1826 P)

theorem ec53021_3195_1_1833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) ec53021_3195_1_34 ec53021_3195_1_363 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1583 P ec53021_3195_1_34 ec53021_3195_1_549 ec53021_3195_1_363 (ec53021_3195_1_1826 P)

theorem ec53021_3195_1_1834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_341 (ec53021_3195_1_1249 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_341 ec53021_3195_1_657 (ec53021_3195_1_1249 P) (ec53021_3195_1_1824 P)

theorem ec53021_3195_1_1836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) ec53021_3195_1_35 ec53021_3195_1_312 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1656 P ec53021_3195_1_35 (ec53021_3195_1_579 P) ec53021_3195_1_312 (ec53021_3195_1_1828 P)

theorem ec53021_3195_1_1838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_229 (ec53021_3195_1_1261 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_229 ec53021_3195_1_55 (ec53021_3195_1_1261 P) (ec53021_3195_1_1829 P)

theorem ec53021_3195_1_1839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_230 (ec53021_3195_1_1134 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_230 (ec53021_3195_1_75 P) (ec53021_3195_1_1134 P) (ec53021_3195_1_1834 P)

theorem ec53021_3195_1_1840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)) ec53021_3195_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_544 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1655 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908790800)) (ec53021_3195_1_1836 P)

theorem ec53021_3195_1_1843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_147 (ec53021_3195_1_1148 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_147 (ec53021_3195_1_138 P) (ec53021_3195_1_1148 P) (ec53021_3195_1_1838 P)

theorem ec53021_3195_1_1844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_127 (ec53021_3195_1_1003 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_127 ec53021_3195_1_55 (ec53021_3195_1_1003 P) (ec53021_3195_1_1839 P)

theorem ec53021_3195_1_1847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_86 ec53021_3195_1_829 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_86 (ec53021_3195_1_564 P) ec53021_3195_1_829 (ec53021_3195_1_1843 P)

theorem ec53021_3195_1_1848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_97 ec53021_3195_1_817 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_97 (ec53021_3195_1_138 P) ec53021_3195_1_817 (ec53021_3195_1_1844 P)

theorem ec53021_3195_1_1851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_638 ec53021_3195_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1627 P ec53021_3195_1_22 ec53021_3195_1_549 ec53021_3195_1_322 (ec53021_3195_1_1847 P)

theorem ec53021_3195_1_1852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) ec53021_3195_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_638 ec53021_3195_1_22) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1629 P ec53021_3195_1_22 ec53021_3195_1_549 ec53021_3195_1_322 (ec53021_3195_1_1847 P)

theorem ec53021_3195_1_1853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) ec53021_3195_1_22 ec53021_3195_1_322 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1625 P ec53021_3195_1_22 ec53021_3195_1_549 ec53021_3195_1_322 (ec53021_3195_1_1847 P)

theorem ec53021_3195_1_1854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) ec53021_3195_1_7 ec53021_3195_1_325 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1640 P ec53021_3195_1_7 ec53021_3195_1_549 ec53021_3195_1_325 (ec53021_3195_1_1848 P)

theorem ec53021_3195_1_1855 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)) ec53021_3195_1_549 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_652 ec53021_3195_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1643 P ec53021_3195_1_7 ec53021_3195_1_549 ec53021_3195_1_325 (ec53021_3195_1_1848 P)

theorem ec53021_3195_1_1856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53021_3195_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_652 ec53021_3195_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1642 P ec53021_3195_1_7 ec53021_3195_1_549 ec53021_3195_1_325 (ec53021_3195_1_1848 P)

theorem ec53021_3195_1_1865 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1057 (Nat.add ec53021_3195_1_811 ec53021_3195_1_1276) (Bool.or Bool.true Bool.true) :=
  ec53021_3195_1_1059 ec53021_3195_1_811 ec53021_3195_1_1276 Bool.true Bool.true (ec53021_3195_1_1063 ec53021_3195_1_748 Bool.true (nat_lit 38399) (ec53021_3195_1_1062 ec53021_3195_1_188 ec53021_3195_1_123 ec53021_3195_1_444 ec53021_3195_1_522 (ec53021_3195_1_1184 (nat_lit 69) ec53021_3195_1_1600) (ec53021_3195_1_1060 ec53021_3195_1_55 ec53021_3195_1_502 (nat_lit 100) (ec53021_3195_1_1046 ec53021_3195_1_152 ec53021_3195_1_55 ec53021_3195_1_731 ec53021_3195_1_1053)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec53021_3195_1_125 ec53021_3195_1_971 (Nat.add ec53021_3195_1_607 ec53021_3195_1_680) ec53021_3195_1_188 ec53021_3195_1_123 (Nat.mul (nat_lit 69) ec53021_3195_1_223) (Nat.mul (nat_lit 100) ec53021_3195_1_427) (ec53021_3195_1_1084 ec53021_3195_1_113 ec53021_3195_1_223 (nat_lit 69) (ec53021_3195_1_1072 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53021_3195_1_1531)) (ec53021_3195_1_1080 ec53021_3195_1_55 ec53021_3195_1_427 (nat_lit 100) (ec53021_3195_1_1066 ec53021_3195_1_82 ec53021_3195_1_55 ec53021_3195_1_832 ec53021_3195_1_1071)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3195_1_1068 ec53021_3195_1_607 ec53021_3195_1_680 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3195_1_1068 ec53021_3195_1_188 ec53021_3195_1_591 ec53021_3195_1_350 ec53021_3195_1_418 (ec53021_3195_1_1080 ec53021_3195_1_113 ec53021_3195_1_259 (nat_lit 69) (ec53021_3195_1_1066 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53021_3195_1_1531)) (ec53021_3195_1_1084 ec53021_3195_1_549 ec53021_3195_1_358 (nat_lit 100) (ec53021_3195_1_1072 ec53021_3195_1_36 ec53021_3195_1_549 ec53021_3195_1_313 ec53021_3195_1_1447)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3195_1_1068 ec53021_3195_1_624 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3195_1_1068 ec53021_3195_1_549 ec53021_3195_1_55 ec53021_3195_1_289 ec53021_3195_1_430 (ec53021_3195_1_1066 ec53021_3195_1_36 ec53021_3195_1_549 ec53021_3195_1_313 ec53021_3195_1_1447) (ec53021_3195_1_1072 ec53021_3195_1_82 ec53021_3195_1_55 ec53021_3195_1_832 ec53021_3195_1_1071) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53021_3195_1_1059 ec53021_3195_1_779 ec53021_3195_1_1020 Bool.true Bool.false (ec53021_3195_1_1063 ec53021_3195_1_730 Bool.true (nat_lit 99) (ec53021_3195_1_1062 ec53021_3195_1_194 ec53021_3195_1_117 ec53021_3195_1_402 ec53021_3195_1_501 (ec53021_3195_1_1184 (nat_lit 61479) ec53021_3195_1_1600) (ec53021_3195_1_1060 ec53021_3195_1_53 ec53021_3195_1_458 (nat_lit 6400) (ec53021_3195_1_1046 ec53021_3195_1_63 ec53021_3195_1_53 ec53021_3195_1_538 ec53021_3195_1_1442)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec53021_3195_1_159 ec53021_3195_1_721 (Nat.add ec53021_3195_1_707 ec53021_3195_1_704) ec53021_3195_1_194 ec53021_3195_1_117 (Nat.mul (nat_lit 61479) ec53021_3195_1_215) (Nat.mul (nat_lit 6400) ec53021_3195_1_356) (ec53021_3195_1_874 ec53021_3195_1_113 ec53021_3195_1_215 (nat_lit 61479) (ec53021_3195_1_863 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53021_3195_1_1455)) (ec53021_3195_1_877 ec53021_3195_1_53 ec53021_3195_1_356 (nat_lit 6400) (ec53021_3195_1_865 ec53021_3195_1_40 ec53021_3195_1_53 ec53021_3195_1_300 ec53021_3195_1_1349)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3195_1_864 ec53021_3195_1_707 ec53021_3195_1_704 Bool.true Bool.false (ec53021_3195_1_868 ec53021_3195_1_639 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3195_1_864 ec53021_3195_1_173 ec53021_3195_1_122 ec53021_3195_1_327 ec53021_3195_1_467 (ec53021_3195_1_877 ec53021_3195_1_113 ec53021_3195_1_254 (nat_lit 20493) (ec53021_3195_1_865 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec53021_3195_1_1455)) (ec53021_3195_1_874 ec53021_3195_1_56 ec53021_3195_1_420 (nat_lit 12800) (ec53021_3195_1_863 ec53021_3195_1_85 ec53021_3195_1_56 ec53021_3195_1_540 ec53021_3195_1_862)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec53021_3195_1_157 ec53021_3195_1_973 (Nat.add ec53021_3195_1_673 ec53021_3195_1_745) ec53021_3195_1_173 ec53021_3195_1_122 (Nat.mul (nat_lit 20493) ec53021_3195_1_263) (Nat.mul (nat_lit 12800) ec53021_3195_1_390) (ec53021_3195_1_1079 ec53021_3195_1_113 ec53021_3195_1_263 (nat_lit 20493) (ec53021_3195_1_1076 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53021_3195_1_1532)) (ec53021_3195_1_1081 ec53021_3195_1_56 ec53021_3195_1_390 (nat_lit 12800) (ec53021_3195_1_1070 ec53021_3195_1_58 ec53021_3195_1_56 ec53021_3195_1_827 ec53021_3195_1_1065)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3195_1_1075 ec53021_3195_1_673 ec53021_3195_1_745 Bool.true Bool.false (ec53021_3195_1_1077 ec53021_3195_1_606 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3195_1_1075 ec53021_3195_1_188 ec53021_3195_1_591 ec53021_3195_1_352 ec53021_3195_1_411 (ec53021_3195_1_1081 ec53021_3195_1_113 ec53021_3195_1_249 (nat_lit 69) (ec53021_3195_1_1070 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53021_3195_1_1532)) (ec53021_3195_1_1079 ec53021_3195_1_549 ec53021_3195_1_343 (nat_lit 100) (ec53021_3195_1_1076 ec53021_3195_1_18 ec53021_3195_1_549 ec53021_3195_1_318 ec53021_3195_1_1446)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53021_3195_1_1077 ec53021_3195_1_693 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53021_3195_1_1075 ec53021_3195_1_583 ec53021_3195_1_104 ec53021_3195_1_423 ec53021_3195_1_456 (ec53021_3195_1_1081 ec53021_3195_1_549 ec53021_3195_1_368 (nat_lit 594) (ec53021_3195_1_1070 ec53021_3195_1_18 ec53021_3195_1_549 ec53021_3195_1_318 ec53021_3195_1_1446)) (ec53021_3195_1_1079 ec53021_3195_1_56 ec53021_3195_1_409 (nat_lit 256) (ec53021_3195_1_1076 ec53021_3195_1_58 ec53021_3195_1_56 ec53021_3195_1_827 ec53021_3195_1_1065)) ec53021_3195_1_381)))))) (ec53021_3195_1_868 ec53021_3195_1_645 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3195_1_864 ec53021_3195_1_110 ec53021_3195_1_53 ec53021_3195_1_477 ec53021_3195_1_349 (ec53021_3195_1_877 ec53021_3195_1_56 ec53021_3195_1_393 (nat_lit 6) (ec53021_3195_1_865 ec53021_3195_1_85 ec53021_3195_1_56 ec53021_3195_1_540 ec53021_3195_1_862)) (ec53021_3195_1_863 ec53021_3195_1_40 ec53021_3195_1_53 ec53021_3195_1_300 ec53021_3195_1_1349) ec53021_3195_1_191)))))) (ec53021_3195_1_1063 ec53021_3195_1_977 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3195_1_1057 ec53021_3195_1_366 ec53021_3195_1_54 ec53021_3195_1_800 ec53021_3195_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec53021_3195_1_1057 ec53021_3195_1_101 ec53021_3195_1_53 ec53021_3195_1_534 ec53021_3195_1_483 (ec53021_3195_1_1061 ec53021_3195_1_55 ec53021_3195_1_499 (nat_lit 6) (ec53021_3195_1_1052 ec53021_3195_1_152 ec53021_3195_1_55 ec53021_3195_1_731 ec53021_3195_1_1053)) (ec53021_3195_1_1052 ec53021_3195_1_63 ec53021_3195_1_53 ec53021_3195_1_538 ec53021_3195_1_1442)) (ec53021_3195_1_1046 ec53021_3195_1_21 ec53021_3195_1_54 ec53021_3195_1_334 ec53021_3195_1_1521) ec53021_3195_1_379)))

theorem ec53021_3195_1_1866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3195_1_101 ec53021_3195_1_53)) (Nat.add ec53021_3195_1_851 ec53021_3195_1_978) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3195_1_1626 P) ec53021_3195_1_101 ec53021_3195_1_53 ec53021_3195_1_851 ec53021_3195_1_978 (ec53021_3195_1_1634 P ec53021_3195_1_55 ec53021_3195_1_828 (nat_lit 6) (ec53021_3195_1_1627 P ec53021_3195_1_229 ec53021_3195_1_55 (ec53021_3195_1_1261 P) (ec53021_3195_1_1829 P))) (ec53021_3195_1_1627 P ec53021_3195_1_556 ec53021_3195_1_53 (ec53021_3195_1_1553 P) (ec53021_3195_1_1783 P))

theorem ec53021_3195_1_1867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) ec53021_3195_1_1501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1224 ec53021_3195_1_1501) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1224 ec53021_3195_1_1501 Bool.false Bool.false (ec53021_3195_1_1595 P ec53021_3195_1_1193 Bool.false (nat_lit 7257599) (ec53021_3195_1_1589 P ec53021_3195_1_549 ec53021_3195_1_55 ec53021_3195_1_686 ec53021_3195_1_904 (ec53021_3195_1_1831 P) (ec53021_3195_1_1584 P ec53021_3195_1_494 ec53021_3195_1_55 (ec53021_3195_1_1465 P) (ec53021_3195_1_1787 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)))

theorem ec53021_3195_1_1868 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1161 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_780 ec53021_3195_1_1161) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_780 ec53021_3195_1_1161 Bool.true Bool.true (ec53021_3195_1_1632 P ec53021_3195_1_744 Bool.true (nat_lit 787358) (ec53021_3195_1_1630 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1626 P)) (ec53021_3195_1_1629 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17160236)) (ec53021_3195_1_1853 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_3195_1_1870 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_975 P) (ec53021_3195_1_536 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_788 ec53021_3195_1_702) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1660 P (ec53021_3195_1_975 P) (ec53021_3195_1_536 P) ec53021_3195_1_788 ec53021_3195_1_702 (ec53021_3195_1_1661 P (ec53021_3195_1_964 P) ec53021_3195_1_768 (nat_lit 2) (ec53021_3195_1_1653 P ec53021_3195_1_360 (ec53021_3195_1_964 P) (ec53021_3195_1_1382 P) (ec53021_3195_1_1801 P))) (ec53021_3195_1_1655 P ec53021_3195_1_139 (ec53021_3195_1_536 P) (ec53021_3195_1_1143 P) (ec53021_3195_1_1815 P))

theorem ec53021_3195_1_1871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) ec53021_3195_1_1164 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_776 ec53021_3195_1_1164) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_776 ec53021_3195_1_1164 Bool.true Bool.true (ec53021_3195_1_1650 P ec53021_3195_1_736 Bool.true (nat_lit 932396) (ec53021_3195_1_1648 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1641 P)) (ec53021_3195_1_1643 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14229188)) (ec53021_3195_1_1854 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_3195_1_1876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_1038 P)) (ec53021_3195_1_568 ec53021_3195_1_509) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (Nat.add (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3195_1_568 ec53021_3195_1_509) (Nat.add ec53021_3195_1_795 ec53021_3195_1_756))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)) (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_991 P) (ec53021_3195_1_1038 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P) (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) (ec53021_3195_1_991 P) (ec53021_3195_1_1038 P) (Nat.add ec53021_3195_1_795 ec53021_3195_1_756) (ec53021_3195_1_568 ec53021_3195_1_509) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1654 P) (ec53021_3195_1_633 P) ec53021_3195_1_582 ec53021_3195_1_795 ec53021_3195_1_756 (ec53021_3195_1_1655 P ec53021_3195_1_433 (ec53021_3195_1_633 P) (ec53021_3195_1_1491 P) (ec53021_3195_1_1792 P)) (ec53021_3195_1_1663 P ec53021_3195_1_549 ec53021_3195_1_729 (nat_lit 1) (ec53021_3195_1_1655 P ec53021_3195_1_238 ec53021_3195_1_549 (ec53021_3195_1_1312 P) (ec53021_3195_1_1806 P))))

theorem ec53021_3195_1_1877 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_3195_1_560 P) (ec53021_3195_1_133 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_954 ec53021_3195_1_890) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1633 P (ec53021_3195_1_560 P) (ec53021_3195_1_133 P) ec53021_3195_1_954 ec53021_3195_1_890 (ec53021_3195_1_1627 P ec53021_3195_1_516 (ec53021_3195_1_560 P) (ec53021_3195_1_1527 P) (ec53021_3195_1_1791 P)) (ec53021_3195_1_1672 P (nat_lit 200) (ec53021_3195_1_1830 P))

theorem ec53021_3195_1_1878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) ec53021_3195_1_1489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1246 ec53021_3195_1_1489) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1246 ec53021_3195_1_1489 Bool.false Bool.false (ec53021_3195_1_1595 P ec53021_3195_1_1229 Bool.false (nat_lit 1209599) (ec53021_3195_1_1589 P ec53021_3195_1_110 ec53021_3195_1_53 ec53021_3195_1_887 ec53021_3195_1_799 (ec53021_3195_1_1593 P ec53021_3195_1_56 ec53021_3195_1_844 (nat_lit 6) (ec53021_3195_1_1585 P ec53021_3195_1_440 ec53021_3195_1_56 (ec53021_3195_1_1390 P) (ec53021_3195_1_1800 P))) (ec53021_3195_1_1584 P ec53021_3195_1_228 ec53021_3195_1_53 (ec53021_3195_1_1260 P) (ec53021_3195_1_1811 P)) ec53021_3195_1_191))

theorem ec53021_3195_1_1880 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_954 ec53021_3195_1_890) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1877 P (ec53021_3195_1_451 P)

theorem ec53021_3195_1_1889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1412 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1303 ec53021_3195_1_1412) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1303 ec53021_3195_1_1412 Bool.false Bool.false (ec53021_3195_1_1632 P ec53021_3195_1_1288 Bool.false (nat_lit 57599) (ec53021_3195_1_1635 P ec53021_3195_1_54 ec53021_3195_1_657 ec53021_3195_1_939 ec53021_3195_1_901 (ec53021_3195_1_1627 P ec53021_3195_1_492 ec53021_3195_1_54 (ec53021_3195_1_1513 P) (ec53021_3195_1_1802 P)) (ec53021_3195_1_1629 P ec53021_3195_1_478 ec53021_3195_1_657 (ec53021_3195_1_1483 P) (ec53021_3195_1_1808 P)) ec53021_3195_1_1035))

theorem ec53021_3195_1_1890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_3195_1_657 ec53021_3195_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_920 ec53021_3195_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1645 P ec53021_3195_1_54 ec53021_3195_1_657 ec53021_3195_1_920 ec53021_3195_1_847 (ec53021_3195_1_1642 P ec53021_3195_1_508 ec53021_3195_1_54 (ec53021_3195_1_1517 P) (ec53021_3195_1_1804 P)) (ec53021_3195_1_1643 P ec53021_3195_1_341 ec53021_3195_1_657 (ec53021_3195_1_1249 P) (ec53021_3195_1_1824 P))

theorem ec53021_3195_1_1891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) ec53021_3195_1_54 ec53021_3195_1_924 → @Eq.{1} Real ec53021_3195_1_54 ec53021_3195_1_366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1285 ec53021_3195_1_924) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1635 P ec53021_3195_1_366 ec53021_3195_1_54 ec53021_3195_1_1285 ec53021_3195_1_924 (ec53021_3195_1_1866 P)

theorem ec53021_3195_1_1892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_920 ec53021_3195_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1890 P ec53021_3195_1_1035

theorem ec53021_3195_1_1893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3195_1_1289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1632 P ec53021_3195_1_1289 Bool.false (nat_lit 6399) (ec53021_3195_1_1880 P)

theorem ec53021_3195_1_1894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_3195_1_583 ec53021_3195_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_715 ec53021_3195_1_891) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1594 P ec53021_3195_1_583 ec53021_3195_1_104 ec53021_3195_1_715 ec53021_3195_1_891 (ec53021_3195_1_1593 P ec53021_3195_1_549 ec53021_3195_1_686 (nat_lit 594) (ec53021_3195_1_1831 P)) (ec53021_3195_1_1592 P ec53021_3195_1_56 ec53021_3195_1_845 (nat_lit 256) (ec53021_3195_1_1584 P ec53021_3195_1_440 ec53021_3195_1_56 (ec53021_3195_1_1390 P) (ec53021_3195_1_1800 P)))

theorem ec53021_3195_1_1895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_715 ec53021_3195_1_891) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1894 P ec53021_3195_1_381

theorem ec53021_3195_1_1901 :
    @LT.lt.{0} Real Real.instLT ec53021_3195_1_177 ec53021_3195_1_120 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec53021_3195_1_270 ec53021_3195_1_917 (Nat.add ec53021_3195_1_811 ec53021_3195_1_1276) ec53021_3195_1_177 ec53021_3195_1_120 (Nat.mul (nat_lit 3519) ec53021_3195_1_292) (Nat.mul (nat_lit 256) ec53021_3195_1_432) (ec53021_3195_1_1060 ec53021_3195_1_113 ec53021_3195_1_292 (nat_lit 3519) (ec53021_3195_1_1046 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec53021_3195_1_1559)) (ec53021_3195_1_1061 ec53021_3195_1_54 ec53021_3195_1_432 (nat_lit 256) (ec53021_3195_1_1052 ec53021_3195_1_21 ec53021_3195_1_54 ec53021_3195_1_334 ec53021_3195_1_1521)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec53021_3195_1_1865

theorem ec53021_3195_1_1905 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.mul (Nat.succ (nat_lit 70399)) ec53021_3195_1_1271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1650 P ec53021_3195_1_1271 Bool.false (nat_lit 70399) (ec53021_3195_1_1892 P)

theorem ec53021_3195_1_1906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_3195_1_988 P) (ec53021_3195_1_928 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_869 ec53021_3195_1_1337) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1633 P (ec53021_3195_1_988 P) (ec53021_3195_1_928 P) ec53021_3195_1_869 ec53021_3195_1_1337 (ec53021_3195_1_1627 P ec53021_3195_1_424 (ec53021_3195_1_988 P) (ec53021_3195_1_1355 P) (ec53021_3195_1_1817 P)) (ec53021_3195_1_1638 P (ec53021_3195_1_560 P) (ec53021_3195_1_570 P) ec53021_3195_1_952 ec53021_3195_1_1039 (ec53021_3195_1_1629 P ec53021_3195_1_516 (ec53021_3195_1_560 P) (ec53021_3195_1_1527 P) (ec53021_3195_1_1791 P)) (ec53021_3195_1_1629 P ec53021_3195_1_618 (ec53021_3195_1_570 P) (ec53021_3195_1_1582 P) (ec53021_3195_1_1624 P)))

theorem ec53021_3195_1_1907 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.mul (Nat.succ (nat_lit 28349)) ec53021_3195_1_1185) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1595 P ec53021_3195_1_1185 Bool.false (nat_lit 28349) (ec53021_3195_1_1895 P)

theorem ec53021_3195_1_1908 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_3195_1_583 ec53021_3195_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_767 ec53021_3195_1_1026) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1631 P ec53021_3195_1_583 ec53021_3195_1_104 ec53021_3195_1_767 ec53021_3195_1_1026 (ec53021_3195_1_1634 P ec53021_3195_1_549 ec53021_3195_1_717 (nat_lit 594) (ec53021_3195_1_1851 P)) (ec53021_3195_1_1637 P ec53021_3195_1_56 ec53021_3195_1_1000 (nat_lit 256) (ec53021_3195_1_1629 P ec53021_3195_1_571 ec53021_3195_1_56 (ec53021_3195_1_1560 P) (ec53021_3195_1_1761 P)))

theorem ec53021_3195_1_1909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_767 ec53021_3195_1_1026) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1908 P ec53021_3195_1_381

theorem ec53021_3195_1_1910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53021_3195_1_101 ec53021_3195_1_53)) (Nat.add ec53021_3195_1_826 ec53021_3195_1_955) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1647 P ec53021_3195_1_101 ec53021_3195_1_53 ec53021_3195_1_826 ec53021_3195_1_955 (ec53021_3195_1_1652 P ec53021_3195_1_55 ec53021_3195_1_793 (nat_lit 6) (ec53021_3195_1_1642 P ec53021_3195_1_127 ec53021_3195_1_55 (ec53021_3195_1_1003 P) (ec53021_3195_1_1839 P))) (ec53021_3195_1_1642 P ec53021_3195_1_514 ec53021_3195_1_53 (ec53021_3195_1_1530 P) (ec53021_3195_1_1795 P))

theorem ec53021_3195_1_1911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_3195_1_583 ec53021_3195_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_751 ec53021_3195_1_1028) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1646 P ec53021_3195_1_583 ec53021_3195_1_104 ec53021_3195_1_751 ec53021_3195_1_1028 (ec53021_3195_1_1652 P ec53021_3195_1_549 ec53021_3195_1_739 (nat_lit 594) (ec53021_3195_1_1856 P)) (ec53021_3195_1_1651 P ec53021_3195_1_56 ec53021_3195_1_1007 (nat_lit 256) (ec53021_3195_1_1643 P ec53021_3195_1_576 ec53021_3195_1_56 (ec53021_3195_1_1570 P) (ec53021_3195_1_1762 P)))

theorem ec53021_3195_1_1912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_751 ec53021_3195_1_1028) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1911 P ec53021_3195_1_381

theorem ec53021_3195_1_1914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1480 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1302 ec53021_3195_1_1480) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1302 ec53021_3195_1_1480 Bool.false Bool.false (ec53021_3195_1_1893 P)

theorem ec53021_3195_1_1921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_560 P) ec53021_3195_1_580) (Nat.add ec53021_3195_1_987 ec53021_3195_1_771) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1641 P) (ec53021_3195_1_560 P) ec53021_3195_1_580 ec53021_3195_1_987 ec53021_3195_1_771 (ec53021_3195_1_1643 P ec53021_3195_1_553 (ec53021_3195_1_560 P) (ec53021_3195_1_1549 P) (ec53021_3195_1_1784 P)) (ec53021_3195_1_1675 P (nat_lit 8) (ec53021_3195_1_1855 P))

theorem ec53021_3195_1_1923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) ec53021_3195_1_1321 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1223 ec53021_3195_1_1321) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1223 ec53021_3195_1_1321 Bool.false Bool.true (ec53021_3195_1_1907 P)

theorem ec53021_3195_1_1924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ (nat_lit 1349)) ec53021_3195_1_1278) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1632 P ec53021_3195_1_1278 Bool.false (nat_lit 1349) (ec53021_3195_1_1909 P)

theorem ec53021_3195_1_1925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1586 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_628 P) ec53021_3195_1_580) (Nat.add ec53021_3195_1_760 ec53021_3195_1_726) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53021_3195_1_1586 P) (ec53021_3195_1_628 P) ec53021_3195_1_580 ec53021_3195_1_760 ec53021_3195_1_726 (ec53021_3195_1_1584 P ec53021_3195_1_130 (ec53021_3195_1_628 P) ec53021_3195_1_974 (ec53021_3195_1_1816 P)) (ec53021_3195_1_1617 P (nat_lit 8) (ec53021_3195_1_1832 P))

theorem ec53021_3195_1_1928 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1125 (Nat.add ec53021_3195_1_340 ec53021_3195_1_408) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53021_3195_1_1125 ec53021_3195_1_177 ec53021_3195_1_120 ec53021_3195_1_340 ec53021_3195_1_408 (ec53021_3195_1_1133 ec53021_3195_1_113 ec53021_3195_1_220 (nat_lit 3519) (ec53021_3195_1_1121 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53021_3195_1_1534)) (ec53021_3195_1_1135 ec53021_3195_1_54 ec53021_3195_1_355 (nat_lit 256) (ec53021_3195_1_1122 ec53021_3195_1_43 ec53021_3195_1_54 ec53021_3195_1_333 ec53021_3195_1_1482)) ec53021_3195_1_1901

theorem ec53021_3195_1_1929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.mul (Nat.succ (nat_lit 1649)) ec53021_3195_1_1280) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1650 P ec53021_3195_1_1280 Bool.false (nat_lit 1649) (ec53021_3195_1_1912 P)

theorem ec53021_3195_1_1930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) ec53021_3195_1_1524 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1284 ec53021_3195_1_1524) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1284 ec53021_3195_1_1524 Bool.false Bool.false (ec53021_3195_1_1905 P)

theorem ec53021_3195_1_1931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1641 P) ec53021_3195_1_54 ec53021_3195_1_921 → @Eq.{1} Real ec53021_3195_1_54 ec53021_3195_1_366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1272 ec53021_3195_1_921) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1645 P ec53021_3195_1_366 ec53021_3195_1_54 ec53021_3195_1_1272 ec53021_3195_1_921 (ec53021_3195_1_1910 P)

theorem ec53021_3195_1_1933 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1125 ec53021_3195_1_672 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1125 (Nat.add ec53021_3195_1_630 ec53021_3195_1_672) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53021_3195_1_1125 ec53021_3195_1_630 ec53021_3195_1_672 Bool.true Bool.false ec53021_3195_1_1928

theorem ec53021_3195_1_1935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_3195_1_657 (ec53021_3195_1_138 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_900 ec53021_3195_1_806) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1631 P ec53021_3195_1_657 (ec53021_3195_1_138 P) ec53021_3195_1_900 ec53021_3195_1_806 (ec53021_3195_1_1627 P ec53021_3195_1_478 ec53021_3195_1_657 (ec53021_3195_1_1483 P) (ec53021_3195_1_1808 P)) (ec53021_3195_1_1629 P ec53021_3195_1_147 (ec53021_3195_1_138 P) (ec53021_3195_1_1148 P) (ec53021_3195_1_1838 P))

theorem ec53021_3195_1_1943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (Nat.add (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3195_1_568 ec53021_3195_1_509) (Nat.add ec53021_3195_1_795 ec53021_3195_1_756))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)) (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_991 P) (ec53021_3195_1_1038 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1876 P (ec53021_3195_1_1653 P ec53021_3195_1_509 (ec53021_3195_1_1038 P) (ec53021_3195_1_1540 P) (ec53021_3195_1_1764 P))

theorem ec53021_3195_1_1944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (Nat.add (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (ec53021_3195_1_568 ec53021_3195_1_509) (Nat.add ec53021_3195_1_795 ec53021_3195_1_756))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)) (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_991 P) (ec53021_3195_1_1038 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1943 P (nat_lit 99)

theorem ec53021_3195_1_1945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669908790800) ec53021_3195_1_544 (ec53021_3195_1_1622 P)) (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_991 P) (ec53021_3195_1_1038 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1944 P (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3195_1_1950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_591 ec53021_3195_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_762 ec53021_3195_1_615) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1660 P ec53021_3195_1_591 ec53021_3195_1_199 ec53021_3195_1_762 ec53021_3195_1_615 (ec53021_3195_1_1661 P ec53021_3195_1_549 ec53021_3195_1_732 (nat_lit 100) (ec53021_3195_1_1653 P ec53021_3195_1_238 ec53021_3195_1_549 (ec53021_3195_1_1312 P) (ec53021_3195_1_1806 P))) (ec53021_3195_1_1663 P ec53021_3195_1_113 ec53021_3195_1_574 (nat_lit 70) (ec53021_3195_1_1840 P))

theorem ec53021_3195_1_1951 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_762 ec53021_3195_1_615) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1950 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec53021_3195_1_1952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) ec53021_3195_1_1510 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1295 ec53021_3195_1_1510) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1295 ec53021_3195_1_1510 Bool.false Bool.false (ec53021_3195_1_1929 P)

theorem ec53021_3195_1_1954 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53021_3195_1_1125 (Nat.add ec53021_3195_1_630 ec53021_3195_1_672) (Bool.or Bool.true Bool.false) :=
  ec53021_3195_1_1933 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53021_3195_1_1125 ec53021_3195_1_605 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53021_3195_1_1125 ec53021_3195_1_54 ec53021_3195_1_657 ec53021_3195_1_328 ec53021_3195_1_413 (ec53021_3195_1_1121 ec53021_3195_1_43 ec53021_3195_1_54 ec53021_3195_1_333 ec53021_3195_1_1482) (ec53021_3195_1_1122 ec53021_3195_1_79 ec53021_3195_1_657 ec53021_3195_1_539 ec53021_3195_1_1130) ec53021_3195_1_1035))

theorem ec53021_3195_1_1956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1297 ec53021_3195_1_1325) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1297 ec53021_3195_1_1325 Bool.false Bool.false (ec53021_3195_1_1595 P ec53021_3195_1_1282 Bool.false (nat_lit 6399) (ec53021_3195_1_1589 P (ec53021_3195_1_133 P) (ec53021_3195_1_560 P) ec53021_3195_1_981 ec53021_3195_1_820 (ec53021_3195_1_1593 P (ec53021_3195_1_75 P) ec53021_3195_1_956 (nat_lit 200) (ec53021_3195_1_1585 P ec53021_3195_1_547 (ec53021_3195_1_75 P) (ec53021_3195_1_1526 P) (ec53021_3195_1_1757 P))) (ec53021_3195_1_1584 P ec53021_3195_1_294 (ec53021_3195_1_560 P) (ec53021_3195_1_1324 P) (ec53021_3195_1_1805 P)) (ec53021_3195_1_451 P))) (ec53021_3195_1_1595 P ec53021_3195_1_1313 Bool.false (nat_lit 6399) (ec53021_3195_1_1588 P (ec53021_3195_1_570 P) (ec53021_3195_1_153 P) ec53021_3195_1_929 ec53021_3195_1_990 (ec53021_3195_1_1585 P ec53021_3195_1_518 (ec53021_3195_1_570 P) (ec53021_3195_1_1499 P) (ec53021_3195_1_1778 P)) (ec53021_3195_1_1592 P (ec53021_3195_1_75 P) ec53021_3195_1_953 (nat_lit 11) (ec53021_3195_1_1777 P)) (ec53021_3195_1_450 P)))

theorem ec53021_3195_1_1958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) ec53021_3195_1_675 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1100 ec53021_3195_1_675) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1662 P ec53021_3195_1_1100 ec53021_3195_1_675 Bool.true Bool.true (ec53021_3195_1_1951 P)

theorem ec53021_3195_1_1960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec53021_3195_1_634 P) (ec53021_3195_1_535 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_650 ec53021_3195_1_655) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1660 P (ec53021_3195_1_634 P) (ec53021_3195_1_535 P) ec53021_3195_1_650 ec53021_3195_1_655 (ec53021_3195_1_1661 P (ec53021_3195_1_596 P) ec53021_3195_1_617 (nat_lit 256) (ec53021_3195_1_1665 P (ec53021_3195_1_579 P) ec53021_3195_1_617 (ec53021_3195_1_1655 P ec53021_3195_1_35 (ec53021_3195_1_579 P) ec53021_3195_1_312 (ec53021_3195_1_1828 P)))) (ec53021_3195_1_1655 P ec53021_3195_1_61 (ec53021_3195_1_535 P) (ec53021_3195_1_841 P) (ec53021_3195_1_1821 P))

theorem ec53021_3195_1_1962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec53021_3195_1_138 P) (ec53021_3195_1_75 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_794 ec53021_3195_1_843) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1631 P (ec53021_3195_1_138 P) (ec53021_3195_1_75 P) ec53021_3195_1_794 ec53021_3195_1_843 (ec53021_3195_1_1627 P ec53021_3195_1_147 (ec53021_3195_1_138 P) (ec53021_3195_1_1148 P) (ec53021_3195_1_1838 P)) (ec53021_3195_1_1830 P)

theorem ec53021_3195_1_1963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_188 ec53021_3195_1_591 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_688 ec53021_3195_1_724) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1590 P ec53021_3195_1_188 ec53021_3195_1_591 ec53021_3195_1_688 ec53021_3195_1_724 (ec53021_3195_1_1593 P ec53021_3195_1_113 ec53021_3195_1_666 (nat_lit 69) (ec53021_3195_1_1585 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 245368988)) (ec53021_3195_1_1833 P))) (ec53021_3195_1_1617 P (nat_lit 100) (ec53021_3195_1_1832 P))

theorem ec53021_3195_1_1964 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_688 ec53021_3195_1_724) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1963 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_3195_1_1966 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_560 P)) (ec53021_3195_1_637 ec53021_3195_1_294) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 245368988) ec53021_3195_1_623 (Nat.add (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3195_1_637 ec53021_3195_1_294) (Nat.add ec53021_3195_1_760 ec53021_3195_1_726))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_979 P) (ec53021_3195_1_560 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P) (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) (ec53021_3195_1_979 P) (ec53021_3195_1_560 P) (Nat.add ec53021_3195_1_760 ec53021_3195_1_726) (ec53021_3195_1_637 ec53021_3195_1_294) (ec53021_3195_1_1925 P)

theorem ec53021_3195_1_1970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_1017 P)) (ec53021_3195_1_676 ec53021_3195_1_382) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 14229188) ec53021_3195_1_652 (Nat.add (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3195_1_676 ec53021_3195_1_382) (Nat.add ec53021_3195_1_987 ec53021_3195_1_771))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)) (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_945 P) (ec53021_3195_1_1017 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P) (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) (ec53021_3195_1_945 P) (ec53021_3195_1_1017 P) (Nat.add ec53021_3195_1_987 ec53021_3195_1_771) (ec53021_3195_1_676 ec53021_3195_1_382) (ec53021_3195_1_1921 P)

theorem ec53021_3195_1_1972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_192 (ec53021_3195_1_596 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_627 ec53021_3195_1_611) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1660 P ec53021_3195_1_192 (ec53021_3195_1_596 P) ec53021_3195_1_627 ec53021_3195_1_611 (ec53021_3195_1_1661 P ec53021_3195_1_113 ec53021_3195_1_584 (nat_lit 18446744073709551616) (ec53021_3195_1_1653 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669908790800)) (ec53021_3195_1_1836 P))) (ec53021_3195_1_1653 P ec53021_3195_1_35 (ec53021_3195_1_579 P) ec53021_3195_1_312 (ec53021_3195_1_1828 P))

theorem ec53021_3195_1_1973 :
    @LT.lt.{0} Real Real.instLT ec53021_3195_1_177 ec53021_3195_1_689 :=
  ec53021_3195_1_250 ec53021_3195_1_1045 ec53021_3195_1_1041 ec53021_3195_1_177 ec53021_3195_1_689 ec53021_3195_1_319 ec53021_3195_1_471 (ec53021_3195_1_1135 ec53021_3195_1_113 ec53021_3195_1_271 (nat_lit 3519) (ec53021_3195_1_1122 (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec53021_3195_1_1534)) (ec53021_3195_1_1133 ec53021_3195_1_657 ec53021_3195_1_414 (nat_lit 256) (ec53021_3195_1_1121 ec53021_3195_1_79 ec53021_3195_1_657 ec53021_3195_1_539 ec53021_3195_1_1130)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec53021_3195_1_1954

theorem ec53021_3195_1_1974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.mul (Nat.succ (nat_lit 240462)) ec53021_3195_1_1117) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1595 P ec53021_3195_1_1117 Bool.true (nat_lit 240462) (ec53021_3195_1_1964 P)

theorem ec53021_3195_1_1977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec53021_3195_1_657 (ec53021_3195_1_138 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_839 ec53021_3195_1_755) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1646 P ec53021_3195_1_657 (ec53021_3195_1_138 P) ec53021_3195_1_839 ec53021_3195_1_755 (ec53021_3195_1_1642 P ec53021_3195_1_341 ec53021_3195_1_657 (ec53021_3195_1_1249 P) (ec53021_3195_1_1824 P)) (ec53021_3195_1_1643 P ec53021_3195_1_97 (ec53021_3195_1_138 P) ec53021_3195_1_817 (ec53021_3195_1_1844 P))

theorem ec53021_3195_1_1982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1626 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_988 P) ec53021_3195_1_582) (Nat.add ec53021_3195_1_881 ec53021_3195_1_754) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1638 P (ec53021_3195_1_988 P) ec53021_3195_1_582 ec53021_3195_1_881 ec53021_3195_1_754 (ec53021_3195_1_1629 P ec53021_3195_1_424 (ec53021_3195_1_988 P) (ec53021_3195_1_1355 P) (ec53021_3195_1_1817 P)) (ec53021_3195_1_1674 P (nat_lit 1) (ec53021_3195_1_1852 P))

theorem ec53021_3195_1_1983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_3195_1_1017 P) (ec53021_3195_1_966 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1306 ec53021_3195_1_883) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1645 P (ec53021_3195_1_966 P) (ec53021_3195_1_1017 P) ec53021_3195_1_1306 ec53021_3195_1_883 (ec53021_3195_1_1647 P (ec53021_3195_1_628 P) (ec53021_3195_1_560 P) ec53021_3195_1_905 ec53021_3195_1_976 (ec53021_3195_1_1642 P ec53021_3195_1_469 (ec53021_3195_1_628 P) (ec53021_3195_1_1488 P) (ec53021_3195_1_1809 P)) (ec53021_3195_1_1642 P ec53021_3195_1_553 (ec53021_3195_1_560 P) (ec53021_3195_1_1549 P) (ec53021_3195_1_1784 P))) (ec53021_3195_1_1643 P ec53021_3195_1_382 (ec53021_3195_1_1017 P) (ec53021_3195_1_1363 P) (ec53021_3195_1_1820 P))

theorem ec53021_3195_1_1985 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_3195_1_54 ec53021_3195_1_366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1250 ec53021_3195_1_722) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1589 P ec53021_3195_1_366 ec53021_3195_1_54 ec53021_3195_1_1250 ec53021_3195_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53021_3195_1_1586 P) ec53021_3195_1_101 ec53021_3195_1_53 ec53021_3195_1_927 ec53021_3195_1_790 (ec53021_3195_1_1593 P ec53021_3195_1_55 ec53021_3195_1_907 (nat_lit 6) (ec53021_3195_1_1585 P ec53021_3195_1_494 ec53021_3195_1_55 (ec53021_3195_1_1465 P) (ec53021_3195_1_1787 P))) (ec53021_3195_1_1585 P ec53021_3195_1_228 ec53021_3195_1_53 (ec53021_3195_1_1260 P) (ec53021_3195_1_1811 P))) (ec53021_3195_1_1584 P ec53021_3195_1_84 ec53021_3195_1_54 ec53021_3195_1_822 (ec53021_3195_1_1822 P))

theorem ec53021_3195_1_1986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec53021_3195_1_564 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (ec53021_3195_1_75 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_878 ec53021_3195_1_758) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1635 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 220) (ec53021_3195_1_75 P)) (ec53021_3195_1_564 P) ec53021_3195_1_878 ec53021_3195_1_758 (ec53021_3195_1_1634 P (ec53021_3195_1_75 P) ec53021_3195_1_850 (nat_lit 220) (ec53021_3195_1_1627 P ec53021_3195_1_362 (ec53021_3195_1_75 P) (ec53021_3195_1_1318 P) (ec53021_3195_1_1823 P))) (ec53021_3195_1_1629 P ec53021_3195_1_86 (ec53021_3195_1_564 P) ec53021_3195_1_829 (ec53021_3195_1_1843 P))

theorem ec53021_3195_1_1987 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1250 ec53021_3195_1_722) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1985 P ec53021_3195_1_379

theorem ec53021_3195_1_1988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_878 ec53021_3195_1_758) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1986 P (ec53021_3195_1_448 P).2.1

theorem ec53021_3195_1_1992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec53021_3195_1_138 P) (ec53021_3195_1_75 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_764 ec53021_3195_1_823) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1646 P (ec53021_3195_1_138 P) (ec53021_3195_1_75 P) ec53021_3195_1_764 ec53021_3195_1_823 (ec53021_3195_1_1642 P ec53021_3195_1_97 (ec53021_3195_1_138 P) ec53021_3195_1_817 (ec53021_3195_1_1844 P)) (ec53021_3195_1_1643 P ec53021_3195_1_230 (ec53021_3195_1_75 P) (ec53021_3195_1_1134 P) (ec53021_3195_1_1834 P))

theorem ec53021_3195_1_1993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1152 P) (Nat.add ec53021_3195_1_340 ec53021_3195_1_453) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53021_3195_1_1152 P) ec53021_3195_1_177 ec53021_3195_1_689 ec53021_3195_1_340 ec53021_3195_1_453 (ec53021_3195_1_1155 P ec53021_3195_1_113 ec53021_3195_1_220 (nat_lit 3519) (ec53021_3195_1_1144 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec53021_3195_1_1548 P))) (ec53021_3195_1_1157 P ec53021_3195_1_657 ec53021_3195_1_413 (nat_lit 256) (ec53021_3195_1_1153 P ec53021_3195_1_79 ec53021_3195_1_657 (ec53021_3195_1_586 P) (ec53021_3195_1_1149 P))) ec53021_3195_1_1973

theorem ec53021_3195_1_1995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1152 P) ec53021_3195_1_678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1152 P) (Nat.add ec53021_3195_1_662 ec53021_3195_1_678) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53021_3195_1_1152 P) ec53021_3195_1_662 ec53021_3195_1_678 Bool.true Bool.false (ec53021_3195_1_1993 P)

theorem ec53021_3195_1_1999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.mul (Nat.succ (nat_lit 1209599)) ec53021_3195_1_1353) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1595 P ec53021_3195_1_1353 Bool.false (nat_lit 1209599) (ec53021_3195_1_1987 P)

theorem ec53021_3195_1_2000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_3195_1_55 ec53021_3195_1_549 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_717 ec53021_3195_1_816) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1635 P ec53021_3195_1_549 ec53021_3195_1_55 ec53021_3195_1_717 ec53021_3195_1_816 (ec53021_3195_1_1851 P) (ec53021_3195_1_1629 P ec53021_3195_1_229 ec53021_3195_1_55 (ec53021_3195_1_1261 P) (ec53021_3195_1_1829 P))

theorem ec53021_3195_1_2001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_717 ec53021_3195_1_816) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2000 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec53021_3195_1_2002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ (nat_lit 6399)) ec53021_3195_1_1209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1632 P ec53021_3195_1_1209 Bool.false (nat_lit 6399) (ec53021_3195_1_1988 P)

theorem ec53021_3195_1_2003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_3195_1_54 ec53021_3195_1_366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1285 ec53021_3195_1_924) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1891 P (ec53021_3195_1_1629 P ec53021_3195_1_492 ec53021_3195_1_54 (ec53021_3195_1_1513 P) (ec53021_3195_1_1802 P))

theorem ec53021_3195_1_2004 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1285 ec53021_3195_1_924) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2003 P ec53021_3195_1_379

theorem ec53021_3195_1_2013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ (nat_lit 345599)) ec53021_3195_1_1168) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1632 P ec53021_3195_1_1168 Bool.false (nat_lit 345599) (ec53021_3195_1_2001 P)

theorem ec53021_3195_1_2019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ (nat_lit 57599)) ec53021_3195_1_1407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1632 P ec53021_3195_1_1407 Bool.false (nat_lit 57599) (ec53021_3195_1_2004 P)

theorem ec53021_3195_1_2020 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_3195_1_55 ec53021_3195_1_549 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_739 ec53021_3195_1_789) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1645 P ec53021_3195_1_549 ec53021_3195_1_55 ec53021_3195_1_739 ec53021_3195_1_789 (ec53021_3195_1_1856 P) (ec53021_3195_1_1643 P ec53021_3195_1_127 ec53021_3195_1_55 (ec53021_3195_1_1003 P) (ec53021_3195_1_1839 P))

theorem ec53021_3195_1_2021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_739 ec53021_3195_1_789) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2020 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec53021_3195_1_2027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.mul (Nat.succ (nat_lit 422399)) ec53021_3195_1_1154) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1650 P ec53021_3195_1_1154 Bool.false (nat_lit 422399) (ec53021_3195_1_2021 P)

theorem ec53021_3195_1_2028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1181 ec53021_3195_1_1518) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1181 ec53021_3195_1_1518 Bool.false Bool.false (ec53021_3195_1_2013 P)

theorem ec53021_3195_1_2032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53021_3195_1_564 P)) (ec53021_3195_1_671 ec53021_3195_1_86) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17160236) ec53021_3195_1_638 (Nat.add (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3195_1_671 ec53021_3195_1_86) (Nat.add ec53021_3195_1_881 ec53021_3195_1_754))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1194 P) (ec53021_3195_1_564 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P) (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) (ec53021_3195_1_1194 P) (ec53021_3195_1_564 P) (Nat.add ec53021_3195_1_881 ec53021_3195_1_754) (ec53021_3195_1_671 ec53021_3195_1_86) (ec53021_3195_1_1982 P)

theorem ec53021_3195_1_2036 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec53021_3195_1_54 ec53021_3195_1_366 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1272 ec53021_3195_1_921) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1931 P (ec53021_3195_1_1643 P ec53021_3195_1_508 ec53021_3195_1_54 (ec53021_3195_1_1517 P) (ec53021_3195_1_1804 P))

theorem ec53021_3195_1_2037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1272 ec53021_3195_1_921) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2036 P ec53021_3195_1_379

theorem ec53021_3195_1_2047 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1222 ec53021_3195_1_1170) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1662 P ec53021_3195_1_1222 ec53021_3195_1_1170 Bool.false Bool.false (ec53021_3195_1_1664 P ec53021_3195_1_1197 Bool.false (nat_lit 99) (ec53021_3195_1_1659 P (ec53021_3195_1_633 P) (ec53021_3195_1_575 P) ec53021_3195_1_797 ec53021_3195_1_831 (ec53021_3195_1_1653 P ec53021_3195_1_433 (ec53021_3195_1_633 P) (ec53021_3195_1_1491 P) (ec53021_3195_1_1792 P)) (ec53021_3195_1_1655 P ec53021_3195_1_452 (ec53021_3195_1_575 P) (ec53021_3195_1_1516 P) (ec53021_3195_1_1785 P)) (ec53021_3195_1_603 P))) (ec53021_3195_1_1664 P ec53021_3195_1_1156 Bool.false (nat_lit 99) (ec53021_3195_1_1659 P (ec53021_3195_1_575 P) (ec53021_3195_1_555 P) ec53021_3195_1_825 ec53021_3195_1_700 (ec53021_3195_1_1653 P ec53021_3195_1_452 (ec53021_3195_1_575 P) (ec53021_3195_1_1516 P) (ec53021_3195_1_1785 P)) (ec53021_3195_1_1653 P ec53021_3195_1_139 (ec53021_3195_1_536 P) (ec53021_3195_1_1143 P) (ec53021_3195_1_1815 P)) (ec53021_3195_1_542 P)))

theorem ec53021_3195_1_2048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.mul (Nat.succ (nat_lit 70399)) ec53021_3195_1_1387) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1650 P ec53021_3195_1_1387 Bool.false (nat_lit 70399) (ec53021_3195_1_2037 P)

theorem ec53021_3195_1_2058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) ec53021_3195_1_1344 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1398 ec53021_3195_1_1344) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1398 ec53021_3195_1_1344 Bool.false Bool.false (ec53021_3195_1_2048 P)

theorem ec53021_3195_1_2060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_188 ec53021_3195_1_591 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_720 ec53021_3195_1_749) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1630 P ec53021_3195_1_188 ec53021_3195_1_591 ec53021_3195_1_720 ec53021_3195_1_749 (ec53021_3195_1_1634 P ec53021_3195_1_113 ec53021_3195_1_694 (nat_lit 69) (ec53021_3195_1_1627 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17160236)) (ec53021_3195_1_1853 P))) (ec53021_3195_1_1674 P (nat_lit 100) (ec53021_3195_1_1852 P))

theorem ec53021_3195_1_2061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_720 ec53021_3195_1_749) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2060 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_3195_1_2063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 245368988) ec53021_3195_1_623 (Nat.add (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3195_1_637 ec53021_3195_1_294) (Nat.add ec53021_3195_1_760 ec53021_3195_1_726))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_979 P) (ec53021_3195_1_560 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1966 P (ec53021_3195_1_1585 P ec53021_3195_1_294 (ec53021_3195_1_560 P) (ec53021_3195_1_1324 P) (ec53021_3195_1_1805 P))

theorem ec53021_3195_1_2064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 245368988) ec53021_3195_1_623 (Nat.add (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) (Nat.mul (Nat.succ (nat_lit 6399)) (Nat.add (ec53021_3195_1_637 ec53021_3195_1_294) (Nat.add ec53021_3195_1_760 ec53021_3195_1_726))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_979 P) (ec53021_3195_1_560 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2063 P (nat_lit 6399)

theorem ec53021_3195_1_2065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245368988) ec53021_3195_1_623 (ec53021_3195_1_1569 P)) (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_979 P) (ec53021_3195_1_560 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2064 P (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3195_1_2070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec53021_3195_1_188 ec53021_3195_1_591 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_727 ec53021_3195_1_757) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1648 P ec53021_3195_1_188 ec53021_3195_1_591 ec53021_3195_1_727 ec53021_3195_1_757 (ec53021_3195_1_1652 P ec53021_3195_1_113 ec53021_3195_1_690 (nat_lit 69) (ec53021_3195_1_1642 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14229188)) (ec53021_3195_1_1854 P))) (ec53021_3195_1_1675 P (nat_lit 100) (ec53021_3195_1_1855 P))

theorem ec53021_3195_1_2071 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_727 ec53021_3195_1_757) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2070 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

theorem ec53021_3195_1_2075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.mul (Nat.succ (nat_lit 11410)) ec53021_3195_1_1139) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1632 P ec53021_3195_1_1139 Bool.true (nat_lit 11410) (ec53021_3195_1_2061 P)

theorem ec53021_3195_1_2076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.mul (Nat.succ (nat_lit 13512)) ec53021_3195_1_1141) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1650 P ec53021_3195_1_1141 Bool.true (nat_lit 13512) (ec53021_3195_1_2071 P)

theorem ec53021_3195_1_2088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1346 ec53021_3195_1_1294) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1346 ec53021_3195_1_1294 Bool.false Bool.false (ec53021_3195_1_1632 P ec53021_3195_1_1341 Bool.false (nat_lit 57599) (ec53021_3195_1_1635 P ec53021_3195_1_110 ec53021_3195_1_53 ec53021_3195_1_1037 ec53021_3195_1_982 (ec53021_3195_1_1634 P ec53021_3195_1_56 ec53021_3195_1_1005 (nat_lit 6) (ec53021_3195_1_1627 P ec53021_3195_1_571 ec53021_3195_1_56 (ec53021_3195_1_1560 P) (ec53021_3195_1_1761 P))) (ec53021_3195_1_1629 P ec53021_3195_1_556 ec53021_3195_1_53 (ec53021_3195_1_1553 P) (ec53021_3195_1_1783 P)) ec53021_3195_1_191)) (ec53021_3195_1_1924 P)

theorem ec53021_3195_1_2091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 14229188) ec53021_3195_1_652 (Nat.add (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3195_1_676 ec53021_3195_1_382) (Nat.add ec53021_3195_1_987 ec53021_3195_1_771))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)) (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_945 P) (ec53021_3195_1_1017 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1970 P (ec53021_3195_1_1642 P ec53021_3195_1_382 (ec53021_3195_1_1017 P) (ec53021_3195_1_1363 P) (ec53021_3195_1_1820 P))

theorem ec53021_3195_1_2092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 14229188) ec53021_3195_1_652 (Nat.add (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) (Nat.mul (Nat.succ (nat_lit 6399)) (Nat.add (ec53021_3195_1_676 ec53021_3195_1_382) (Nat.add ec53021_3195_1_987 ec53021_3195_1_771))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)) (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_945 P) (ec53021_3195_1_1017 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2091 P (nat_lit 6399)

theorem ec53021_3195_1_2093 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14229188) ec53021_3195_1_652 (ec53021_3195_1_1618 P)) (Nat.add ec53021_3195_1_1668 ec53021_3195_1_1707) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_945 P) (ec53021_3195_1_1017 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2092 P (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3195_1_2101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1514 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1498 ec53021_3195_1_1514) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1498 ec53021_3195_1_1514 Bool.false Bool.false (ec53021_3195_1_2088 P)

theorem ec53021_3195_1_2109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1100 ec53021_3195_1_675) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1958 P (ec53021_3195_1_1664 P ec53021_3195_1_621 Bool.true (nat_lit 120892581961462917470617529) (ec53021_3195_1_1660 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_574 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1654 P)) (ec53021_3195_1_1840 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec53021_3195_1_2117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_747 ec53021_3195_1_1132) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_747 ec53021_3195_1_1132 Bool.true Bool.true (ec53021_3195_1_1595 P ec53021_3195_1_683 Bool.true (nat_lit 16591946) (ec53021_3195_1_1590 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53021_3195_1_113 (nat_lit 0) ec53021_3195_1_663 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53021_3195_1_1586 P)) (ec53021_3195_1_1584 P (nat_lit 1) ec53021_3195_1_113 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 245368988)) (ec53021_3195_1_1833 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53021_3195_1_1974 P)

theorem ec53021_3195_1_2120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) ec53021_3195_1_1519 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1283 ec53021_3195_1_1519) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1662 P ec53021_3195_1_1283 ec53021_3195_1_1519 Bool.true Bool.false (ec53021_3195_1_2109 P)

theorem ec53021_3195_1_2123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1263 ec53021_3195_1_1493) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1263 ec53021_3195_1_1493 Bool.false Bool.false (ec53021_3195_1_1595 P ec53021_3195_1_1240 Bool.false (nat_lit 6399) (ec53021_3195_1_1588 P (ec53021_3195_1_628 P) (ec53021_3195_1_570 P) ec53021_3195_1_772 ec53021_3195_1_935 (ec53021_3195_1_1585 P ec53021_3195_1_130 (ec53021_3195_1_628 P) ec53021_3195_1_974 (ec53021_3195_1_1816 P)) (ec53021_3195_1_1584 P ec53021_3195_1_518 (ec53021_3195_1_570 P) (ec53021_3195_1_1499 P) (ec53021_3195_1_1778 P)) (ec53021_3195_1_562 P))) (ec53021_3195_1_1956 P)

theorem ec53021_3195_1_2125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1269 ec53021_3195_1_1433) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1662 P ec53021_3195_1_1269 ec53021_3195_1_1433 Bool.false Bool.false (ec53021_3195_1_1664 P ec53021_3195_1_1252 Bool.false (nat_lit 99) (ec53021_3195_1_1658 P (ec53021_3195_1_996 P) (ec53021_3195_1_1038 P) ec53021_3195_1_870 ec53021_3195_1_853 (ec53021_3195_1_1763 P) (ec53021_3195_1_1655 P ec53021_3195_1_509 (ec53021_3195_1_1038 P) (ec53021_3195_1_1540 P) (ec53021_3195_1_1764 P)) (ec53021_3195_1_1010 P))) (ec53021_3195_1_2047 P)

theorem ec53021_3195_1_2130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1268 ec53021_3195_1_1359) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1268 ec53021_3195_1_1359 Bool.false Bool.false (ec53021_3195_1_1595 P ec53021_3195_1_1256 Bool.false (nat_lit 1209599) (ec53021_3195_1_1589 P ec53021_3195_1_54 ec53021_3195_1_657 ec53021_3195_1_742 ec53021_3195_1_983 (ec53021_3195_1_1585 P ec53021_3195_1_84 ec53021_3195_1_54 ec53021_3195_1_822 (ec53021_3195_1_1822 P)) (ec53021_3195_1_1584 P ec53021_3195_1_587 ec53021_3195_1_657 (ec53021_3195_1_1543 P) (ec53021_3195_1_1587 P)) ec53021_3195_1_1035)) (ec53021_3195_1_1999 P)

theorem ec53021_3195_1_2134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17160236) ec53021_3195_1_638 (Nat.add (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) (Nat.mul (Nat.succ n) (Nat.add (ec53021_3195_1_671 ec53021_3195_1_86) (Nat.add ec53021_3195_1_881 ec53021_3195_1_754))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1194 P) (ec53021_3195_1_564 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2032 P (ec53021_3195_1_1627 P ec53021_3195_1_86 (ec53021_3195_1_564 P) ec53021_3195_1_829 (ec53021_3195_1_1843 P))

theorem ec53021_3195_1_2135 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 17160236) ec53021_3195_1_638 (Nat.add (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) (Nat.mul (Nat.succ (nat_lit 6399)) (Nat.add (ec53021_3195_1_671 ec53021_3195_1_86) (Nat.add ec53021_3195_1_881 ec53021_3195_1_754))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1194 P) (ec53021_3195_1_564 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2134 P (nat_lit 6399)

theorem ec53021_3195_1_2136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17160236) ec53021_3195_1_638 (ec53021_3195_1_1615 P)) (Nat.add ec53021_3195_1_1670 ec53021_3195_1_1742) Bool.true → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1194 P) (ec53021_3195_1_564 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2135 P (@Eq.refl.{1} Bool Bool.true)

theorem ec53021_3195_1_2139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1328 ec53021_3195_1_1230) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1328 ec53021_3195_1_1230 Bool.false Bool.false (ec53021_3195_1_1632 P ec53021_3195_1_1311 Bool.false (nat_lit 6399) (ec53021_3195_1_1633 P (ec53021_3195_1_570 P) (ec53021_3195_1_153 P) ec53021_3195_1_1033 ec53021_3195_1_882 (ec53021_3195_1_1627 P ec53021_3195_1_618 (ec53021_3195_1_570 P) (ec53021_3195_1_1582 P) (ec53021_3195_1_1624 P)) (ec53021_3195_1_1672 P (nat_lit 11) (ec53021_3195_1_1830 P)) (ec53021_3195_1_450 P))) (ec53021_3195_1_2002 P)

theorem ec53021_3195_1_2146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1398 ec53021_3195_1_1344) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2058 P (ec53021_3195_1_1650 P ec53021_3195_1_1338 Bool.false (nat_lit 70399) (ec53021_3195_1_1645 P ec53021_3195_1_110 ec53021_3195_1_53 ec53021_3195_1_1022 ec53021_3195_1_960 (ec53021_3195_1_1652 P ec53021_3195_1_56 ec53021_3195_1_998 (nat_lit 6) (ec53021_3195_1_1642 P ec53021_3195_1_576 ec53021_3195_1_56 (ec53021_3195_1_1570 P) (ec53021_3195_1_1762 P))) (ec53021_3195_1_1643 P ec53021_3195_1_514 ec53021_3195_1_53 (ec53021_3195_1_1530 P) (ec53021_3195_1_1795 P)) ec53021_3195_1_191))

theorem ec53021_3195_1_2156 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1314 ec53021_3195_1_1172) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1314 ec53021_3195_1_1172 Bool.false Bool.false (ec53021_3195_1_1650 P ec53021_3195_1_1305 Bool.false (nat_lit 6399) (ec53021_3195_1_1645 P (ec53021_3195_1_153 P) (ec53021_3195_1_570 P) ec53021_3195_1_840 ec53021_3195_1_1024 (ec53021_3195_1_1652 P (ec53021_3195_1_75 P) ec53021_3195_1_821 (nat_lit 11) (ec53021_3195_1_1642 P ec53021_3195_1_230 (ec53021_3195_1_75 P) (ec53021_3195_1_1134 P) (ec53021_3195_1_1834 P))) (ec53021_3195_1_1643 P ec53021_3195_1_619 (ec53021_3195_1_570 P) (ec53021_3195_1_1596 P) (ec53021_3195_1_1644 P)) (ec53021_3195_1_450 P))) (ec53021_3195_1_2027 P)

theorem ec53021_3195_1_2159 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1303 ec53021_3195_1_1412) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1889 P (ec53021_3195_1_2019 P)

theorem ec53021_3195_1_2169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_780 ec53021_3195_1_1161) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1868 P (ec53021_3195_1_2075 P)

theorem ec53021_3195_1_2171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_776 ec53021_3195_1_1164) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1871 P (ec53021_3195_1_2076 P)

theorem ec53021_3195_1_2210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1224 ec53021_3195_1_1501) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1867 P (ec53021_3195_1_2130 P)

theorem ec53021_3195_1_2213 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1223 ec53021_3195_1_1321) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1923 P (ec53021_3195_1_2117 P)

theorem ec53021_3195_1_2215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1335 ec53021_3195_1_1456) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1335 ec53021_3195_1_1456 Bool.false Bool.false (ec53021_3195_1_1650 P ec53021_3195_1_1316 Bool.false (nat_lit 6399) (ec53021_3195_1_1645 P (ec53021_3195_1_570 P) (ec53021_3195_1_628 P) ec53021_3195_1_1030 ec53021_3195_1_903 (ec53021_3195_1_1642 P ec53021_3195_1_619 (ec53021_3195_1_570 P) (ec53021_3195_1_1596 P) (ec53021_3195_1_1644 P)) (ec53021_3195_1_1643 P ec53021_3195_1_469 (ec53021_3195_1_628 P) (ec53021_3195_1_1488 P) (ec53021_3195_1_1809 P)) (ec53021_3195_1_562 P))) (ec53021_3195_1_2156 P)

theorem ec53021_3195_1_2216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) ec53021_3195_1_1541 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1550 ec53021_3195_1_1541) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1550 ec53021_3195_1_1541 Bool.false Bool.false (ec53021_3195_1_2210 P)

theorem ec53021_3195_1_2218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) ec53021_3195_1_1546 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1460 ec53021_3195_1_1546) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1460 ec53021_3195_1_1546 Bool.true Bool.false (ec53021_3195_1_2213 P)

theorem ec53021_3195_1_2222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1302 ec53021_3195_1_1480) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1914 P (ec53021_3195_1_2139 P)

theorem ec53021_3195_1_2228 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1284 ec53021_3195_1_1524) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1930 P (ec53021_3195_1_2146 P)

theorem ec53021_3195_1_2232 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) ec53021_3195_1_1555 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1641 P) (Nat.add ec53021_3195_1_1576 ec53021_3195_1_1555) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1649 P ec53021_3195_1_1576 ec53021_3195_1_1555 Bool.false Bool.false (ec53021_3195_1_2228 P)

theorem ec53021_3195_1_2239 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1181 ec53021_3195_1_1518) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2028 P (ec53021_3195_1_2159 P)

theorem ec53021_3195_1_2241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) ec53021_3195_1_1628 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1626 P) (Nat.add ec53021_3195_1_1557 ec53021_3195_1_1628) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1636 P ec53021_3195_1_1557 ec53021_3195_1_1628 Bool.false Bool.false (ec53021_3195_1_2239 P)

theorem ec53021_3195_1_2242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1283 ec53021_3195_1_1519) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2120 P (ec53021_3195_1_2125 P)

theorem ec53021_3195_1_2244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) ec53021_3195_1_1577 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1654 P) (Nat.add ec53021_3195_1_1568 ec53021_3195_1_1577) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1662 P ec53021_3195_1_1568 ec53021_3195_1_1577 Bool.true Bool.true (ec53021_3195_1_2242 P)

theorem ec53021_3195_1_2261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1460 ec53021_3195_1_1546) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_2218 P (ec53021_3195_1_2123 P)

theorem ec53021_3195_1_2262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) ec53021_3195_1_1700 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1586 P) (Nat.add ec53021_3195_1_1667 ec53021_3195_1_1700) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec53021_3195_1_1591 P ec53021_3195_1_1667 ec53021_3195_1_1700 Bool.true Bool.false (ec53021_3195_1_2261 P)

theorem ec53021_3195_1_2363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_144 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1462 P r

theorem ec53021_3195_1_2369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1611 P r

theorem ec53021_3195_1_2371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1468 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1468 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1477 P r

theorem ec53021_3195_1_2375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_144 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1464 P r

theorem ec53021_3195_1_2381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_288 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1604 P r

theorem ec53021_3195_1_2385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1467 P r

theorem ec53021_3195_1_2388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1473 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1473 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1473 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1478 P r

theorem ec53021_3195_1_2392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) ec53021_3195_1_20 (ec53021_3195_1_1016 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1744 P r

theorem ec53021_3195_1_2395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_155 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1469 P r

theorem ec53021_3195_1_2396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_155 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1476 P r

theorem ec53021_3195_1_2398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1607 P r

theorem ec53021_3195_1_2399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_1183 P r

theorem ec53021_3195_1_2400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec53021_3195_1_949 P r)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_965 P r

theorem ec53021_3195_1_2402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), Not (@LE.le.{0} Real Real.instLE (ec53021_3195_1_1389 P r) (ec53021_3195_1_1009 P)) → @LT.lt.{0} Real Real.instLT (ec53021_3195_1_1009 P) (ec53021_3195_1_2367 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (h : Not (@LE.le.{0} Real Real.instLE (ec53021_3195_1_1389 P r) (ec53021_3195_1_1009 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53021_3195_1_2367 P r) (ec53021_3195_1_1009 P) h

theorem ec53021_3195_1_2407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2369 P r

theorem ec53021_3195_1_2408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_144 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2363 P r

theorem ec53021_3195_1_2409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec53021_3195_1_288 (ec53021_3195_1_1599 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_288 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2381 P r

theorem ec53021_3195_1_2414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1605 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2398 P r

theorem ec53021_3195_1_2417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53021_3195_1_144 (ec53021_3195_1_1453 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_144 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2375 P r

theorem ec53021_3195_1_2420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) ec53021_3195_1_20 (ec53021_3195_1_1016 P r) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2392 P r

theorem ec53021_3195_1_2421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1473 P r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1473 P r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53021_3195_1_1473 P r) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2388 P r

theorem ec53021_3195_1_2425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1468 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53021_3195_1_1468 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2371 P r

theorem ec53021_3195_1_2426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53021_3195_1_155 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2395 P r

theorem ec53021_3195_1_2430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53021_3195_1_962 P r) (ec53021_3195_1_595 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2399 P r

theorem ec53021_3195_1_2431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec53021_3195_1_155 (ec53021_3195_1_1451 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_155 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2396 P r

theorem ec53021_3195_1_2433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53021_3195_1_141 (ec53021_3195_1_1450 P r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53021_3195_1_141 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (r : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Plan P) ↦ ec53021_3195_1_2385 P r

end Plan

/-! ## Assembling on common lists -/

/-! ## Invoking the construction at sufficiently large q -/

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


