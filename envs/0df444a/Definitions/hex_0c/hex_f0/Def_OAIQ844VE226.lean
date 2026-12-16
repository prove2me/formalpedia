-- Prove2me | Definitions.hex_0c.hex_f0.Def_OAIQ844VE226
-- name    : OAIQ844VE226
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:47:05.799953+00:00
-- url     : https://prove2.me/theorems/0cf0df73-d36b-5fa2-b4d6-3dccf55460ce
-- title:
--   Definitions bundle OAIQ844VE226 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 833 declarations of OpenAI's Lean: 833 definitions. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.base`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_183`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_189`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_19`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_2`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec73979_1394_1_203` and 793 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_FullProbeCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE212` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE237`, `OAIQ844VE239`, `OAIQ844VE240`, `OAIQ844VE241`, `OAIQ844VE242`, `OAIQ844VE243`, `OAIQ844VE244` and `OAIQ844VE245`.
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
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
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_e6.hex_55.Def_OAIQ844VE212

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

@[reducible] noncomputable def ec96553_3747_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_242

@[reducible] noncomputable def ec96553_3747_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_233

@[reducible] noncomputable def ec96553_3747_1_352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_311

@[reducible] noncomputable def ec96553_3747_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_286

@[reducible] noncomputable def ec96553_3747_1_356 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_298

@[reducible] noncomputable def ec96553_3747_1_362 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_288

@[reducible] noncomputable def ec96553_3747_1_363 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_291

@[reducible] noncomputable def ec96553_3747_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_289

@[reducible] noncomputable def ec96553_3747_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_363

@[reducible] noncomputable def ec96553_3747_1_383 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_352

@[reducible] noncomputable def ec96553_3747_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_362

@[reducible] noncomputable def ec96553_3747_1_392 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_355

@[reducible] noncomputable def ec96553_3747_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_364

@[reducible] noncomputable def ec96553_3747_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_353

@[reducible] noncomputable def ec96553_3747_1_398 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_356

@[reducible] noncomputable def ec96553_3747_1_405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_392

@[reducible] noncomputable def ec96553_3747_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_397

@[reducible] noncomputable def ec96553_3747_1_407 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_394

@[reducible] noncomputable def ec96553_3747_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_398

@[reducible] noncomputable def ec96553_3747_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_382

@[reducible] noncomputable def ec96553_3747_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_383

@[reducible] noncomputable def ec96553_3747_1_419 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_386

@[reducible] noncomputable def ec96553_3747_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_418

@[reducible] noncomputable def ec96553_3747_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_419

@[reducible] noncomputable def ec96553_3747_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_411

@[reducible] noncomputable def ec96553_3747_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_407

@[reducible] noncomputable def ec96553_3747_1_440 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_405

@[reducible] noncomputable def ec96553_3747_1_441 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_406

@[reducible] noncomputable def ec96553_3747_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_408

@[reducible] noncomputable def ec96553_3747_1_459 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_449

@[reducible] noncomputable def ec96553_3747_1_461 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_426

@[reducible] noncomputable def ec96553_3747_1_463 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_441

@[reducible] noncomputable def ec96553_3747_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_429

@[reducible] noncomputable def ec96553_3747_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_435

@[reducible] noncomputable def ec96553_3747_1_472 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_440

@[reducible] noncomputable def ec96553_3747_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_428

@[reducible] noncomputable def ec96553_3747_1_483 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_463

@[reducible] noncomputable def ec96553_3747_1_487 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_461

@[reducible] noncomputable def ec96553_3747_1_490 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_473

@[reducible] noncomputable def ec96553_3747_1_492 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_472

@[reducible] noncomputable def ec96553_3747_1_494 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_467

@[reducible] noncomputable def ec96553_3747_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_469

@[reducible] noncomputable def ec96553_3747_1_499 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_459

@[reducible] noncomputable def ec96553_3747_1_506 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_483

@[reducible] noncomputable def ec96553_3747_1_507 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_492

@[reducible] noncomputable def ec96553_3747_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_496

@[reducible] noncomputable def ec96553_3747_1_514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_490

@[reducible] noncomputable def ec96553_3747_1_515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_494

@[reducible] noncomputable def ec96553_3747_1_519 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_487

@[reducible] noncomputable def ec96553_3747_1_520 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_499

@[reducible] noncomputable def ec96553_3747_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_507

@[reducible] noncomputable def ec96553_3747_1_529 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_506

@[reducible] noncomputable def ec96553_3747_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_515

@[reducible] noncomputable def ec96553_3747_1_533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_519

@[reducible] noncomputable def ec96553_3747_1_535 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_508

@[reducible] noncomputable def ec96553_3747_1_536 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_520

@[reducible] noncomputable def ec96553_3747_1_538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_514

@[reducible] noncomputable def ec96553_3747_1_544 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_529

@[reducible] noncomputable def ec96553_3747_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_536

@[reducible] noncomputable def ec96553_3747_1_550 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_531

@[reducible] noncomputable def ec96553_3747_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_533

@[reducible] noncomputable def ec96553_3747_1_553 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_527

@[reducible] noncomputable def ec96553_3747_1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_535

@[reducible] noncomputable def ec96553_3747_1_556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_538

@[reducible] noncomputable def ec96553_3747_1_565 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_547

@[reducible] noncomputable def ec96553_3747_1_566 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_551

@[reducible] noncomputable def ec96553_3747_1_568 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_554

@[reducible] noncomputable def ec96553_3747_1_577 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_556

@[reducible] noncomputable def ec96553_3747_1_578 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_544

@[reducible] noncomputable def ec96553_3747_1_580 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_550

@[reducible] noncomputable def ec96553_3747_1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_553

@[reducible] noncomputable def ec96553_3747_1_587 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_568

@[reducible] noncomputable def ec96553_3747_1_594 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_577

@[reducible] noncomputable def ec96553_3747_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_566

@[reducible] noncomputable def ec96553_3747_1_596 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_580

@[reducible] noncomputable def ec96553_3747_1_597 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_578

@[reducible] noncomputable def ec96553_3747_1_600 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_583

@[reducible] noncomputable def ec96553_3747_1_601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_565

@[reducible] noncomputable def ec96553_3747_1_608 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_596

@[reducible] noncomputable def ec96553_3747_1_610 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_600

@[reducible] noncomputable def ec96553_3747_1_613 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_587

@[reducible] noncomputable def ec96553_3747_1_615 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_601

@[reducible] noncomputable def ec96553_3747_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_597

@[reducible] noncomputable def ec96553_3747_1_619 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_595

@[reducible] noncomputable def ec96553_3747_1_621 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_594

@[reducible] noncomputable def ec96553_3747_1_624 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_613

@[reducible] noncomputable def ec96553_3747_1_626 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_619

@[reducible] noncomputable def ec96553_3747_1_630 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_610

@[reducible] noncomputable def ec96553_3747_1_634 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_615

@[reducible] noncomputable def ec96553_3747_1_635 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_608

@[reducible] noncomputable def ec96553_3747_1_636 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_621

@[reducible] noncomputable def ec96553_3747_1_637 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_618

@[reducible] noncomputable def ec96553_3747_1_648 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_624

@[reducible] noncomputable def ec96553_3747_1_649 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_626

@[reducible] noncomputable def ec96553_3747_1_650 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_634

@[reducible] noncomputable def ec96553_3747_1_653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_637

@[reducible] noncomputable def ec96553_3747_1_655 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_635

@[reducible] noncomputable def ec96553_3747_1_656 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_636

@[reducible] noncomputable def ec96553_3747_1_659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_630

@[reducible] noncomputable def ec96553_3747_1_664 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_648

@[reducible] noncomputable def ec96553_3747_1_665 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_656

@[reducible] noncomputable def ec96553_3747_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_653

@[reducible] noncomputable def ec96553_3747_1_667 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_649

@[reducible] noncomputable def ec96553_3747_1_669 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_650

@[reducible] noncomputable def ec96553_3747_1_670 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_655

@[reducible] noncomputable def ec96553_3747_1_671 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_659

@[reducible] noncomputable def ec96553_3747_1_683 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_665

@[reducible] noncomputable def ec96553_3747_1_687 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_666

@[reducible] noncomputable def ec96553_3747_1_689 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_670

@[reducible] noncomputable def ec96553_3747_1_692 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_664

@[reducible] noncomputable def ec96553_3747_1_694 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_667

@[reducible] noncomputable def ec96553_3747_1_697 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_671

@[reducible] noncomputable def ec96553_3747_1_698 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_669

@[reducible] noncomputable def ec96553_3747_1_702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_687

@[reducible] noncomputable def ec96553_3747_1_704 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_694

@[reducible] noncomputable def ec96553_3747_1_705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_683

@[reducible] noncomputable def ec96553_3747_1_708 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_697

@[reducible] noncomputable def ec96553_3747_1_709 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_689

@[reducible] noncomputable def ec96553_3747_1_710 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_692

@[reducible] noncomputable def ec96553_3747_1_711 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_698

@[reducible] noncomputable def ec96553_3747_1_718 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_710

@[reducible] noncomputable def ec96553_3747_1_724 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_711

@[reducible] noncomputable def ec96553_3747_1_726 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_709

@[reducible] noncomputable def ec96553_3747_1_727 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_708

@[reducible] noncomputable def ec96553_3747_1_731 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_704

@[reducible] noncomputable def ec96553_3747_1_739 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_705

@[reducible] noncomputable def ec96553_3747_1_745 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_724

@[reducible] noncomputable def ec96553_3747_1_748 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_726

@[reducible] noncomputable def ec96553_3747_1_751 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_731

@[reducible] noncomputable def ec96553_3747_1_754 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_739

@[reducible] noncomputable def ec96553_3747_1_756 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_718

@[reducible] noncomputable def ec96553_3747_1_764 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_745

@[reducible] noncomputable def ec96553_3747_1_767 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_756

@[reducible] noncomputable def ec96553_3747_1_769 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_754

@[reducible] noncomputable def ec96553_3747_1_773 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_751

@[reducible] noncomputable def ec96553_3747_1_775 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_748

@[reducible] noncomputable def ec96553_3747_1_788 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_767

@[reducible] noncomputable def ec96553_3747_1_789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_775

@[reducible] noncomputable def ec96553_3747_1_793 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_773

@[reducible] noncomputable def ec96553_3747_1_794 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_769

@[reducible] noncomputable def ec96553_3747_1_796 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_764

@[reducible] noncomputable def ec96553_3747_1_807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_793

@[reducible] noncomputable def ec96553_3747_1_810 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_788

@[reducible] noncomputable def ec96553_3747_1_811 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_789

@[reducible] noncomputable def ec96553_3747_1_812 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_794

@[reducible] noncomputable def ec96553_3747_1_837 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_809

@[reducible] noncomputable def ec96553_3747_1_839 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_807

@[reducible] noncomputable def ec96553_3747_1_843 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_810

@[reducible] noncomputable def ec96553_3747_1_846 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_812

@[reducible] noncomputable def ec96553_3747_1_848 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_811

@[reducible] noncomputable def ec96553_3747_1_858 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_848

@[reducible] noncomputable def ec96553_3747_1_868 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_837

@[reducible] noncomputable def ec96553_3747_1_875 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_846

@[reducible] noncomputable def ec96553_3747_1_894 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_868

@[reducible] noncomputable def ec96553_3747_1_915 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_875

@[reducible] noncomputable def ec96553_3747_1_932 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_915

@[reducible] noncomputable def ec96553_3747_1_958 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_932

@[reducible] noncomputable def ec96553_3747_1_1809 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_16) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_130 (ec96553_3747_1_1331 g T) (ec96553_3747_1_1024 g T)

@[reducible] noncomputable def ec96553_3747_1_1810 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_1726 g T ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1832 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1752 g T a ec96553_3747_1_330

@[reducible] noncomputable def ec96553_3747_1_1836 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_3747_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1115 g T a (ec96553_3747_1_1387 g T a)

@[reducible] noncomputable def ec96553_3747_1_1838 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_271) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_271 ec96553_3747_1_638 (ec96553_3747_1_1587 g T)

@[reducible] noncomputable def ec96553_3747_1_1851 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_204 (ec96553_3747_1_1809 g T)

@[reducible] noncomputable def ec96553_3747_1_1858 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_172) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_172 (ec96553_3747_1_1220 g T a) ec96553_3747_1_1219

@[reducible] noncomputable def ec96553_3747_1_1873 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_349 (ec96553_3747_1_1546 g T a) (ec96553_3747_1_759 g T)

@[reducible] noncomputable def ec96553_3747_1_1883 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_265 (ec96553_3747_1_1836 g T a)

@[reducible] noncomputable def ec96553_3747_1_1928 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_298) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_298 ec96553_3747_1_98 (ec96553_3747_1_1838 g T)

@[reducible] noncomputable def ec96553_3747_1_1969 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_355) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_355 (ec96553_3747_1_800 g T a) (ec96553_3747_1_1635 g T a)

@[reducible] noncomputable def ec96553_3747_1_1973 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_353) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_353 (ec96553_3747_1_800 g T a) (ec96553_3747_1_1634 g T a)

@[reducible] noncomputable def ec96553_3747_1_1976 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_354) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_393 (ec96553_3747_1_781 g T) (ec96553_3747_1_1651 g T a)

@[reducible] noncomputable def ec96553_3747_1_1977 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_364) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_364 (ec96553_3747_1_781 g T) (ec96553_3747_1_1644 g T a)

@[reducible] noncomputable def ec96553_3747_1_1980 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_352) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_352 (ec96553_3747_1_781 g T) (ec96553_3747_1_1650 g T a)

@[reducible] noncomputable def ec96553_3747_1_1988 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_356) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_356 ec96553_3747_1_93 (ec96553_3747_1_1928 g T)

@[reducible] noncomputable def ec96553_3747_1_2003 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_351 (ec96553_3747_1_834 g T) (ec96553_3747_1_1659 g T a)

@[reducible] noncomputable def ec96553_3747_1_2018 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_291) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_291 (ec96553_3747_1_1220 g T a) (ec96553_3747_1_1563 g T)

@[reducible] noncomputable def ec96553_3747_1_2024 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1082 g T (ec96553_3747_1_1669 g T a)

@[reducible] noncomputable def ec96553_3747_1_2075 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_398) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_398 ec96553_3747_1_84 (ec96553_3747_1_1988 g T)

@[reducible] noncomputable def ec96553_3747_1_2078 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_363) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_363 ec96553_3747_1_98 (ec96553_3747_1_2018 g T a)

@[reducible] noncomputable def ec96553_3747_1_2082 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_3747_1_1527 g a (ec96553_3747_1_1585 g)

@[reducible] noncomputable def ec96553_3747_1_2090 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_521 (ec96553_3747_1_2024 g T a)

@[reducible] noncomputable def ec96553_3747_1_2123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_382) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_382 ec96553_3747_1_93 (ec96553_3747_1_2078 g T a)

@[reducible] noncomputable def ec96553_3747_1_2132 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_242) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_242 (ec96553_3747_1_1043 g T a) (ec96553_3747_1_1858 g T a)

@[reducible] noncomputable def ec96553_3747_1_2143 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_354) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_393 (ec96553_3747_1_1220 g T a) (ec96553_3747_1_1762 g T a)

@[reducible] noncomputable def ec96553_3747_1_2148 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_390) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_417 ec96553_3747_1_638 (ec96553_3747_1_1976 g T a)

@[reducible] noncomputable def ec96553_3747_1_2150 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_383) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_383 ec96553_3747_1_638 (ec96553_3747_1_1980 g T a)

@[reducible] noncomputable def ec96553_3747_1_2151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_394) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_394 ec96553_3747_1_638 (ec96553_3747_1_1977 g T a)

@[reducible] noncomputable def ec96553_3747_1_2163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_288) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_288 ec96553_3747_1_98 (ec96553_3747_1_2132 g T a)

@[reducible] noncomputable def ec96553_3747_1_2166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_397) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_397 (ec96553_3747_1_781 g T) (ec96553_3747_1_1973 g T a)

@[reducible] noncomputable def ec96553_3747_1_2169 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_392) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_392 (ec96553_3747_1_781 g T) (ec96553_3747_1_1969 g T a)

@[reducible] noncomputable def ec96553_3747_1_2171 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_411) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_411 ec96553_3747_1_84 (ec96553_3747_1_2123 g T a)

@[reducible] noncomputable def ec96553_3747_1_2176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_390) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_417 ec96553_3747_1_98 (ec96553_3747_1_2143 g T a)

@[reducible] noncomputable def ec96553_3747_1_2181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_418) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_418 ec96553_3747_1_98 (ec96553_3747_1_2150 g T a)

@[reducible] noncomputable def ec96553_3747_1_2182 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_407) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_407 ec96553_3747_1_98 (ec96553_3747_1_2151 g T a)

@[reducible] noncomputable def ec96553_3747_1_2183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_409) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_443 ec96553_3747_1_98 (ec96553_3747_1_2148 g T a)

@[reducible] noncomputable def ec96553_3747_1_2192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_362) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_362 ec96553_3747_1_93 (ec96553_3747_1_2163 g T a)

@[reducible] noncomputable def ec96553_3747_1_2204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1752 g T a (ec96553_3747_1_1669 g T a)

@[reducible] noncomputable def ec96553_3747_1_2206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_409) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_443 ec96553_3747_1_93 (ec96553_3747_1_2176 g T a)

@[reducible] noncomputable def ec96553_3747_1_2216 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_426) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_426 ec96553_3747_1_93 (ec96553_3747_1_2181 g T a)

@[reducible] noncomputable def ec96553_3747_1_2218 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_435) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_435 ec96553_3747_1_93 (ec96553_3747_1_2182 g T a)

@[reducible] noncomputable def ec96553_3747_1_2219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_439) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_465 ec96553_3747_1_93 (ec96553_3747_1_2183 g T a)

@[reducible] noncomputable def ec96553_3747_1_2223 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_386) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_386 ec96553_3747_1_84 (ec96553_3747_1_2192 g T a)

@[reducible] noncomputable def ec96553_3747_1_2239 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_408) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_408 (ec96553_3747_1_1114 g T) (ec96553_3747_1_2075 g T)

@[reducible] noncomputable def ec96553_3747_1_2241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1752 g T a (ec96553_3747_1_1810 g T)

@[reducible] noncomputable def ec96553_3747_1_2243 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_521 (ec96553_3747_1_2204 g T a)

@[reducible] noncomputable def ec96553_3747_1_2247 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_439) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_465 ec96553_3747_1_84 (ec96553_3747_1_2206 g T a)

@[reducible] noncomputable def ec96553_3747_1_2250 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_405) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_405 ec96553_3747_1_638 (ec96553_3747_1_2169 g T a)

@[reducible] noncomputable def ec96553_3747_1_2251 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_406) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_406 ec96553_3747_1_638 (ec96553_3747_1_2166 g T a)

@[reducible] noncomputable def ec96553_3747_1_2256 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_469) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_469 ec96553_3747_1_84 (ec96553_3747_1_2218 g T a)

@[reducible] noncomputable def ec96553_3747_1_2257 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_466) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_486 ec96553_3747_1_84 (ec96553_3747_1_2219 g T a)

@[reducible] noncomputable def ec96553_3747_1_2258 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_461) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_461 ec96553_3747_1_84 (ec96553_3747_1_2216 g T a)

@[reducible] noncomputable def ec96553_3747_1_2268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_351 (ec96553_3747_1_1653 g T) (ec96553_3747_1_2003 g T a)

@[reducible] noncomputable def ec96553_3747_1_2270 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1726 g T (ec96553_3747_1_2024 g T a)

@[reducible] noncomputable def ec96553_3747_1_2271 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1752 g T a (ec96553_3747_1_2024 g T a)

@[reducible] noncomputable def ec96553_3747_1_2277 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_429) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_429 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2171 g T a)

@[reducible] noncomputable def ec96553_3747_1_2282 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_521 (ec96553_3747_1_2271 g T a)

@[reducible] noncomputable def ec96553_3747_1_2289 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_441) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_441 (ec96553_3747_1_713 g) (ec96553_3747_1_2251 g T a)

@[reducible] noncomputable def ec96553_3747_1_2291 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_440) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_440 (ec96553_3747_1_713 g) (ec96553_3747_1_2250 g T a)

@[reducible] noncomputable def ec96553_3747_1_2297 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_419) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_419 (ec96553_3747_1_1114 g T) (ec96553_3747_1_2223 g T a)

@[reducible] noncomputable def ec96553_3747_1_2298 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_449) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_449 (ec96553_3747_1_924 g) (ec96553_3747_1_2239 g T)

@[reducible] noncomputable def ec96553_3747_1_2311 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_472) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_472 ec96553_3747_1_98 (ec96553_3747_1_2291 g T a)

@[reducible] noncomputable def ec96553_3747_1_2312 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_463) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_463 ec96553_3747_1_98 (ec96553_3747_1_2289 g T a)

@[reducible] noncomputable def ec96553_3747_1_2322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_459) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_459 (ec96553_3747_1_154 T) (ec96553_3747_1_2298 g T)

@[reducible] noncomputable def ec96553_3747_1_2330 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_466) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_486 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2247 g T a)

@[reducible] noncomputable def ec96553_3747_1_2336 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_487) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_487 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2258 g T a)

@[reducible] noncomputable def ec96553_3747_1_2337 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_496) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_496 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2256 g T a)

@[reducible] noncomputable def ec96553_3747_1_2338 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_495) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_509 (ec96553_3747_1_1331 g T) (ec96553_3747_1_2257 g T a)

@[reducible] noncomputable def ec96553_3747_1_2339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_492) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_492 ec96553_3747_1_93 (ec96553_3747_1_2311 g T a)

@[reducible] noncomputable def ec96553_3747_1_2340 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_483) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_483 ec96553_3747_1_93 (ec96553_3747_1_2312 g T a)

@[reducible] noncomputable def ec96553_3747_1_2342 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_499) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_499 (ec96553_3747_1_83 g) (ec96553_3747_1_2322 g T)

@[reducible] noncomputable def ec96553_3747_1_2351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_506) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_506 ec96553_3747_1_84 (ec96553_3747_1_2340 g T a)

@[reducible] noncomputable def ec96553_3747_1_2352 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_507) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_507 ec96553_3747_1_84 (ec96553_3747_1_2339 g T a)

@[reducible] noncomputable def ec96553_3747_1_2353 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_428) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_428 (ec96553_3747_1_924 g) (ec96553_3747_1_2297 g T a)

@[reducible] noncomputable def ec96553_3747_1_2354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_467) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_467 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2277 g T a)

@[reducible] noncomputable def ec96553_3747_1_2358 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_520) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_520 (ec96553_3747_1_91 g) (ec96553_3747_1_2342 g T)

@[reducible] noncomputable def ec96553_3747_1_2368 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_351 (ec96553_3747_1_1671 g T a) (ec96553_3747_1_2268 g T a)

@[reducible] noncomputable def ec96553_3747_1_2372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_473) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_473 (ec96553_3747_1_154 T) (ec96553_3747_1_2353 g T a)

@[reducible] noncomputable def ec96553_3747_1_2375 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_494) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_494 (ec96553_3747_1_154 T) (ec96553_3747_1_2354 g T a)

@[reducible] noncomputable def ec96553_3747_1_2376 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1752 g T a (ec96553_3747_1_2270 g T a)

@[reducible] noncomputable def ec96553_3747_1_2382 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_536) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_536 (ec96553_3747_1_464 g) (ec96553_3747_1_2358 g T)

@[reducible] noncomputable def ec96553_3747_1_2383 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_495) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_509 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2330 g T a)

@[reducible] noncomputable def ec96553_3747_1_2384 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_529) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_529 (ec96553_3747_1_593 g) (ec96553_3747_1_2351 g T a)

@[reducible] noncomputable def ec96553_3747_1_2385 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_527) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_527 (ec96553_3747_1_593 g) (ec96553_3747_1_2352 g T a)

@[reducible] noncomputable def ec96553_3747_1_2386 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_521 (ec96553_3747_1_2376 g T a)

@[reducible] noncomputable def ec96553_3747_1_2387 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_515) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_515 (ec96553_3747_1_83 g) (ec96553_3747_1_2375 g T a)

@[reducible] noncomputable def ec96553_3747_1_2388 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_490) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_490 (ec96553_3747_1_358 g) (ec96553_3747_1_2372 g T a)

@[reducible] noncomputable def ec96553_3747_1_2389 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_519) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_519 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2336 g T a)

@[reducible] noncomputable def ec96553_3747_1_2390 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_513) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_532 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2338 g T a)

@[reducible] noncomputable def ec96553_3747_1_2391 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_508) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_508 (ec96553_3747_1_1191 g T a) (ec96553_3747_1_2337 g T a)

@[reducible] noncomputable def ec96553_3747_1_2396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_513) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_532 (ec96553_3747_1_154 T) (ec96553_3747_1_2383 g T a)

@[reducible] noncomputable def ec96553_3747_1_2401 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_553) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_553 (ec96553_3747_1_154 T) (ec96553_3747_1_2385 g T a)

@[reducible] noncomputable def ec96553_3747_1_2402 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_544) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_544 (ec96553_3747_1_154 T) (ec96553_3747_1_2384 g T a)

@[reducible] noncomputable def ec96553_3747_1_2404 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_531) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_531 (ec96553_3747_1_91 g) (ec96553_3747_1_2387 g T a)

@[reducible] noncomputable def ec96553_3747_1_2405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_514) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_514 (ec96553_3747_1_83 g) (ec96553_3747_1_2388 g T a)

@[reducible] noncomputable def ec96553_3747_1_2408 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_533) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_533 (ec96553_3747_1_154 T) (ec96553_3747_1_2389 g T a)

@[reducible] noncomputable def ec96553_3747_1_2409 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_535) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_535 (ec96553_3747_1_154 T) (ec96553_3747_1_2391 g T a)

@[reducible] noncomputable def ec96553_3747_1_2410 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_537) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_549 (ec96553_3747_1_154 T) (ec96553_3747_1_2390 g T a)

@[reducible] noncomputable def ec96553_3747_1_2411 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_547) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_547 (ec96553_3747_1_462 g) (ec96553_3747_1_2382 g T)

@[reducible] noncomputable def ec96553_3747_1_2417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_537) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_549 (ec96553_3747_1_83 g) (ec96553_3747_1_2396 g T a)

@[reducible] noncomputable def ec96553_3747_1_2423 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_538) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_538 (ec96553_3747_1_91 g) (ec96553_3747_1_2405 g T a)

@[reducible] noncomputable def ec96553_3747_1_2425 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_551) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_551 (ec96553_3747_1_83 g) (ec96553_3747_1_2408 g T a)

@[reducible] noncomputable def ec96553_3747_1_2426 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_546) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_574 (ec96553_3747_1_83 g) (ec96553_3747_1_2410 g T a)

@[reducible] noncomputable def ec96553_3747_1_2427 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_554) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_554 (ec96553_3747_1_83 g) (ec96553_3747_1_2409 g T a)

@[reducible] noncomputable def ec96553_3747_1_2433 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_550) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_550 (ec96553_3747_1_462 g) (ec96553_3747_1_2404 g T a)

@[reducible] noncomputable def ec96553_3747_1_2435 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_546) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_574 (ec96553_3747_1_91 g) (ec96553_3747_1_2417 g T a)

@[reducible] noncomputable def ec96553_3747_1_2436 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_583) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_583 (ec96553_3747_1_559 g) (ec96553_3747_1_2401 g T a)

@[reducible] noncomputable def ec96553_3747_1_2437 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_578) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_578 (ec96553_3747_1_559 g) (ec96553_3747_1_2402 g T a)

@[reducible] noncomputable def ec96553_3747_1_2438 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_568) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_568 (ec96553_3747_1_91 g) (ec96553_3747_1_2427 g T a)

@[reducible] noncomputable def ec96553_3747_1_2439 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_582) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_589 (ec96553_3747_1_91 g) (ec96553_3747_1_2426 g T a)

@[reducible] noncomputable def ec96553_3747_1_2440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_566) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_566 (ec96553_3747_1_91 g) (ec96553_3747_1_2425 g T a)

@[reducible] noncomputable def ec96553_3747_1_2441 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_565) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_565 (ec96553_3747_1_642 g) (ec96553_3747_1_2411 g T)

@[reducible] noncomputable def ec96553_3747_1_2444 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_556) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_556 (ec96553_3747_1_464 g) (ec96553_3747_1_2423 g T a)

@[reducible] noncomputable def ec96553_3747_1_2445 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_600) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_600 ec96553_3747_1_85 (ec96553_3747_1_2436 g T a)

@[reducible] noncomputable def ec96553_3747_1_2446 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_597) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_597 ec96553_3747_1_85 (ec96553_3747_1_2437 g T a)

@[reducible] noncomputable def ec96553_3747_1_2447 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_582) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_589 (ec96553_3747_1_462 g) (ec96553_3747_1_2435 g T a)

@[reducible] noncomputable def ec96553_3747_1_2448 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_601) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_601 ec96553_3747_1_89 (ec96553_3747_1_2441 g T)

@[reducible] noncomputable def ec96553_3747_1_2449 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_587) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_587 (ec96553_3747_1_462 g) (ec96553_3747_1_2438 g T a)

@[reducible] noncomputable def ec96553_3747_1_2450 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_595) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_595 (ec96553_3747_1_462 g) (ec96553_3747_1_2440 g T a)

@[reducible] noncomputable def ec96553_3747_1_2451 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_592) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_617 (ec96553_3747_1_462 g) (ec96553_3747_1_2439 g T a)

@[reducible] noncomputable def ec96553_3747_1_2454 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_618) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_618 (ec96553_3747_1_83 g) (ec96553_3747_1_2446 g T a)

@[reducible] noncomputable def ec96553_3747_1_2455 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_610) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_610 (ec96553_3747_1_83 g) (ec96553_3747_1_2445 g T a)

@[reducible] noncomputable def ec96553_3747_1_2460 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_580) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_580 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2433 g T a)

@[reducible] noncomputable def ec96553_3747_1_2462 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_615) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_615 (ec96553_3747_1_510 g) (ec96553_3747_1_2448 g T)

@[reducible] noncomputable def ec96553_3747_1_2463 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_630) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_630 (ec96553_3747_1_91 g) (ec96553_3747_1_2455 g T a)

@[reducible] noncomputable def ec96553_3747_1_2464 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_637) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_637 (ec96553_3747_1_91 g) (ec96553_3747_1_2454 g T a)

@[reducible] noncomputable def ec96553_3747_1_2468 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_577) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_577 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2444 g T a)

@[reducible] noncomputable def ec96553_3747_1_2473 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_613) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_613 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2449 g T a)

@[reducible] noncomputable def ec96553_3747_1_2474 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_616) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_628 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2451 g T a)

@[reducible] noncomputable def ec96553_3747_1_2475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_619) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_619 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2450 g T a)

@[reducible] noncomputable def ec96553_3747_1_2479 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_592) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_617 (ec96553_3747_1_1365 g T) (ec96553_3747_1_2447 g T a)

@[reducible] noncomputable def ec96553_3747_1_2481 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_659) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_659 (ec96553_3747_1_462 g) (ec96553_3747_1_2463 g T a)

@[reducible] noncomputable def ec96553_3747_1_2482 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_653) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_653 (ec96553_3747_1_462 g) (ec96553_3747_1_2464 g T a)

@[reducible] noncomputable def ec96553_3747_1_2488 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_634) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_634 (ec96553_3747_1_713 g) (ec96553_3747_1_2462 g T)

@[reducible] noncomputable def ec96553_3747_1_2491 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_627) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_657 ec96553_3747_1_89 (ec96553_3747_1_2474 g T a)

@[reducible] noncomputable def ec96553_3747_1_2492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_624) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_624 ec96553_3747_1_89 (ec96553_3747_1_2473 g T a)

@[reducible] noncomputable def ec96553_3747_1_2493 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_626) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_626 ec96553_3747_1_89 (ec96553_3747_1_2475 g T a)

@[reducible] noncomputable def ec96553_3747_1_2498 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_596) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_596 (ec96553_3747_1_1221 g) (ec96553_3747_1_2460 g T a)

@[reducible] noncomputable def ec96553_3747_1_2499 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_671) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_671 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2481 g T a)

@[reducible] noncomputable def ec96553_3747_1_2500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_666) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_666 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2482 g T a)

@[reducible] noncomputable def ec96553_3747_1_2507 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_594) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_594 (ec96553_3747_1_1221 g) (ec96553_3747_1_2468 g T a)

@[reducible] noncomputable def ec96553_3747_1_2508 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_650) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_650 (ec96553_3747_1_479 g) (ec96553_3747_1_2488 g T)

@[reducible] noncomputable def ec96553_3747_1_2512 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_616) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_628 (ec96553_3747_1_1221 g) (ec96553_3747_1_2479 g T a)

@[reducible] noncomputable def ec96553_3747_1_2514 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_654) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_668 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2491 g T a)

@[reducible] noncomputable def ec96553_3747_1_2515 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_649) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_649 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2493 g T a)

@[reducible] noncomputable def ec96553_3747_1_2516 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_648) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_648 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2492 g T a)

@[reducible] noncomputable def ec96553_3747_1_2517 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_608) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_608 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2498 g T a)

@[reducible] noncomputable def ec96553_3747_1_2518 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_621) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_621 (ec96553_3747_1_642 g) (ec96553_3747_1_2507 g T a)

@[reducible] noncomputable def ec96553_3747_1_2519 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_669) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_669 (ec96553_3747_1_593 g) (ec96553_3747_1_2508 g T)

@[reducible] noncomputable def ec96553_3747_1_2523 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638028) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638028) ec96553_3747_1_687) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638028) ec96553_3747_1_687 (ec96553_3747_1_979 g T) (ec96553_3747_1_2500 g T a)

@[reducible] noncomputable def ec96553_3747_1_2524 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_697) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_697 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2499 g T a)

@[reducible] noncomputable def ec96553_3747_1_2525 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_635) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_635 ec96553_3747_1_89 (ec96553_3747_1_2517 g T a)

@[reducible] noncomputable def ec96553_3747_1_2527 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_636) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_636 ec96553_3747_1_89 (ec96553_3747_1_2518 g T a)

@[reducible] noncomputable def ec96553_3747_1_2528 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_698) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_698 (ec96553_3747_1_222 g T) (ec96553_3747_1_2519 g T)

@[reducible] noncomputable def ec96553_3747_1_2529 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_672) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_696 (ec96553_3747_1_713 g) (ec96553_3747_1_2514 g T a)

@[reducible] noncomputable def ec96553_3747_1_2530 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_667) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_667 (ec96553_3747_1_713 g) (ec96553_3747_1_2515 g T a)

@[reducible] noncomputable def ec96553_3747_1_2531 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_664) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_664 (ec96553_3747_1_713 g) (ec96553_3747_1_2516 g T a)

@[reducible] noncomputable def ec96553_3747_1_2532 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_627) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_657 (ec96553_3747_1_997 g T a) (ec96553_3747_1_2512 g T a)

@[reducible] noncomputable def ec96553_3747_1_2536 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638028) ec96553_3747_1_702 (ec96553_3747_1_2523 g T a)

@[reducible] noncomputable def ec96553_3747_1_2549 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_711) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_711 (ec96553_3747_1_106 g) (ec96553_3747_1_2528 g T)

@[reducible] noncomputable def ec96553_3747_1_2550 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_654) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_668 ec96553_3747_1_89 (ec96553_3747_1_2532 g T a)

@[reducible] noncomputable def ec96553_3747_1_2553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4695638036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4695638036) ec96553_3747_1_708) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4695638036) ec96553_3747_1_708 (ec96553_3747_1_979 g T) (ec96553_3747_1_2524 g T a)

@[reducible] noncomputable def ec96553_3747_1_2554 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_692) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_692 (ec96553_3747_1_593 g) (ec96553_3747_1_2531 g T a)

@[reducible] noncomputable def ec96553_3747_1_2555 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_694) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_694 (ec96553_3747_1_593 g) (ec96553_3747_1_2530 g T a)

@[reducible] noncomputable def ec96553_3747_1_2556 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_695) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_707 (ec96553_3747_1_593 g) (ec96553_3747_1_2529 g T a)

@[reducible] noncomputable def ec96553_3747_1_2560 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_655) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_655 (ec96553_3747_1_1113 g) (ec96553_3747_1_2525 g T a)

@[reducible] noncomputable def ec96553_3747_1_2561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_656) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_656 (ec96553_3747_1_1113 g) (ec96553_3747_1_2527 g T a)

@[reducible] noncomputable def ec96553_3747_1_2564 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_724) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_724 (ec96553_3747_1_559 g) (ec96553_3747_1_2549 g T)

@[reducible] noncomputable def ec96553_3747_1_2566 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4695638036) ec96553_3747_1_727 (ec96553_3747_1_2553 g T a)

@[reducible] noncomputable def ec96553_3747_1_2583 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_710) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_710 (ec96553_3747_1_559 g) (ec96553_3747_1_2554 g T a)

@[reducible] noncomputable def ec96553_3747_1_2584 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_704) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_704 (ec96553_3747_1_559 g) (ec96553_3747_1_2555 g T a)

@[reducible] noncomputable def ec96553_3747_1_2585 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_706) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_721 (ec96553_3747_1_559 g) (ec96553_3747_1_2556 g T a)

@[reducible] noncomputable def ec96553_3747_1_2586 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_665) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_665 (ec96553_3747_1_510 g) (ec96553_3747_1_2561 g T a)

@[reducible] noncomputable def ec96553_3747_1_2587 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_672) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_696 (ec96553_3747_1_1113 g) (ec96553_3747_1_2550 g T a)

@[reducible] noncomputable def ec96553_3747_1_2589 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_745) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_745 ec96553_3747_1_85 (ec96553_3747_1_2564 g T)

@[reducible] noncomputable def ec96553_3747_1_2593 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_670) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_670 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2560 g T a)

@[reducible] noncomputable def ec96553_3747_1_2596 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_731) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_731 ec96553_3747_1_85 (ec96553_3747_1_2584 g T a)

@[reducible] noncomputable def ec96553_3747_1_2597 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_720) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_753 ec96553_3747_1_85 (ec96553_3747_1_2585 g T a)

@[reducible] noncomputable def ec96553_3747_1_2599 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_718) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_718 ec96553_3747_1_85 (ec96553_3747_1_2583 g T a)

@[reducible] noncomputable def ec96553_3747_1_2601 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_683) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_683 (ec96553_3747_1_713 g) (ec96553_3747_1_2586 g T a)

@[reducible] noncomputable def ec96553_3747_1_2602 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_695) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_707 (ec96553_3747_1_800 g T a) (ec96553_3747_1_2587 g T a)

@[reducible] noncomputable def ec96553_3747_1_2603 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_689) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_689 (ec96553_3747_1_713 g) (ec96553_3747_1_2593 g T a)

@[reducible] noncomputable def ec96553_3747_1_2605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5145136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5145136) ec96553_3747_1_764) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5145136) ec96553_3747_1_764 (ec96553_3747_1_979 g T) (ec96553_3747_1_2589 g T)

@[reducible] noncomputable def ec96553_3747_1_2606 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_705) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_705 ec96553_3747_1_87 (ec96553_3747_1_2601 g T a)

@[reducible] noncomputable def ec96553_3747_1_2607 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_751) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_751 (ec96553_3747_1_947 g T) (ec96553_3747_1_2596 g T a)

@[reducible] noncomputable def ec96553_3747_1_2608 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_756) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_756 (ec96553_3747_1_947 g T) (ec96553_3747_1_2599 g T a)

@[reducible] noncomputable def ec96553_3747_1_2609 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_755) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_771 (ec96553_3747_1_947 g T) (ec96553_3747_1_2597 g T a)

@[reducible] noncomputable def ec96553_3747_1_2610 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_709) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_709 ec96553_3747_1_87 (ec96553_3747_1_2603 g T a)

@[reducible] noncomputable def ec96553_3747_1_2616 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5145136) ec96553_3747_1_796 (ec96553_3747_1_2605 g T)

@[reducible] noncomputable def ec96553_3747_1_2627 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_706) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_721 (ec96553_3747_1_713 g) (ec96553_3747_1_2602 g T a)

@[reducible] noncomputable def ec96553_3747_1_2632 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_767) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_767 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2608 g T a)

@[reducible] noncomputable def ec96553_3747_1_2633 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_763) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_785 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2609 g T a)

@[reducible] noncomputable def ec96553_3747_1_2634 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_773) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_773 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2607 g T a)

@[reducible] noncomputable def ec96553_3747_1_2635 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_720) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_753 ec96553_3747_1_87 (ec96553_3747_1_2627 g T a)

@[reducible] noncomputable def ec96553_3747_1_2636 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_739) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_739 (ec96553_3747_1_830 g T a) (ec96553_3747_1_2606 g T a)

@[reducible] noncomputable def ec96553_3747_1_2637 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_726) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_726 (ec96553_3747_1_593 g) (ec96553_3747_1_2610 g T a)

@[reducible] noncomputable def ec96553_3747_1_2641 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_755) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_771 (ec96553_3747_1_593 g) (ec96553_3747_1_2635 g T a)

@[reducible] noncomputable def ec96553_3747_1_2642 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_748) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_748 (ec96553_3747_1_559 g) (ec96553_3747_1_2637 g T a)

@[reducible] noncomputable def ec96553_3747_1_2643 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_754) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_754 (ec96553_3747_1_606 g T) (ec96553_3747_1_2636 g T a)

@[reducible] noncomputable def ec96553_3747_1_2644 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_788) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_788 (ec96553_3747_1_762 g T) (ec96553_3747_1_2632 g T a)

@[reducible] noncomputable def ec96553_3747_1_2645 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_793) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_793 (ec96553_3747_1_762 g T) (ec96553_3747_1_2634 g T a)

@[reducible] noncomputable def ec96553_3747_1_2646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_784) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_817 (ec96553_3747_1_762 g T) (ec96553_3747_1_2633 g T a)

@[reducible] noncomputable def ec96553_3747_1_2648 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_775) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_775 ec96553_3747_1_85 (ec96553_3747_1_2642 g T a)

@[reducible] noncomputable def ec96553_3747_1_2649 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_769) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_769 (ec96553_3747_1_404 g a) (ec96553_3747_1_2643 g T a)

@[reducible] noncomputable def ec96553_3747_1_2652 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_763) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_785 (ec96553_3747_1_559 g) (ec96553_3747_1_2641 g T a)

@[reducible] noncomputable def ec96553_3747_1_2659 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 75121819984) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 75121819984) ec96553_3747_1_810) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 75121819984) ec96553_3747_1_810 (ec96553_3747_1_979 g T) (ec96553_3747_1_2644 g T a)

@[reducible] noncomputable def ec96553_3747_1_2660 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_809) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_835 (ec96553_3747_1_979 g T) (ec96553_3747_1_2646 g T a)

@[reducible] noncomputable def ec96553_3747_1_2661 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18780455104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18780455104) ec96553_3747_1_807) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18780455104) ec96553_3747_1_807 (ec96553_3747_1_979 g T) (ec96553_3747_1_2645 g T a)

@[reducible] noncomputable def ec96553_3747_1_2662 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_784) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_817 ec96553_3747_1_85 (ec96553_3747_1_2652 g T a)

@[reducible] noncomputable def ec96553_3747_1_2665 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_794) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_794 (ec96553_3747_1_479 g) (ec96553_3747_1_2649 g T a)

@[reducible] noncomputable def ec96553_3747_1_2666 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_789) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_789 (ec96553_3747_1_947 g T) (ec96553_3747_1_2648 g T a)

@[reducible] noncomputable def ec96553_3747_1_2669 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_2660 g T a)

@[reducible] noncomputable def ec96553_3747_1_2672 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18780455104) ec96553_3747_1_839 (ec96553_3747_1_2661 g T a)

@[reducible] noncomputable def ec96553_3747_1_2674 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75121819984) ec96553_3747_1_843 (ec96553_3747_1_2659 g T a)

@[reducible] noncomputable def ec96553_3747_1_2717 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_812) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_812 (ec96553_3747_1_593 g) (ec96553_3747_1_2665 g T a)

@[reducible] noncomputable def ec96553_3747_1_2718 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_811) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_811 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2666 g T a)

@[reducible] noncomputable def ec96553_3747_1_2719 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_809) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_835 (ec96553_3747_1_947 g T) (ec96553_3747_1_2662 g T a)

@[reducible] noncomputable def ec96553_3747_1_2721 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_846) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_846 (ec96553_3747_1_222 g T) (ec96553_3747_1_2717 g T a)

@[reducible] noncomputable def ec96553_3747_1_2722 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_837) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_837 (ec96553_3747_1_541 g T a) (ec96553_3747_1_2719 g T a)

@[reducible] noncomputable def ec96553_3747_1_2723 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9393373408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9393373408) ec96553_3747_1_848) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9393373408) ec96553_3747_1_848 (ec96553_3747_1_762 g T) (ec96553_3747_1_2718 g T a)

@[reducible] noncomputable def ec96553_3747_1_2724 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_875) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_875 (ec96553_3747_1_106 g) (ec96553_3747_1_2721 g T a)

@[reducible] noncomputable def ec96553_3747_1_2731 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9393373408) ec96553_3747_1_858 (ec96553_3747_1_2723 g T a)

@[reducible] noncomputable def ec96553_3747_1_2748 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18782552352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18782552352) ec96553_3747_1_868) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18782552352) ec96553_3747_1_868 (ec96553_3747_1_762 g T) (ec96553_3747_1_2722 g T a)

@[reducible] noncomputable def ec96553_3747_1_2749 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_915) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_915 (ec96553_3747_1_559 g) (ec96553_3747_1_2724 g T a)

@[reducible] noncomputable def ec96553_3747_1_2755 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18782552352) ec96553_3747_1_894 (ec96553_3747_1_2748 g T a)

@[reducible] noncomputable def ec96553_3747_1_2768 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 236048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 236048) ec96553_3747_1_932) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 236048) ec96553_3747_1_932 ec96553_3747_1_85 (ec96553_3747_1_2749 g T a)

@[reducible] noncomputable def ec96553_3747_1_2773 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 236048) ec96553_3747_1_958 (ec96553_3747_1_2768 g T a)

@[reducible] noncomputable def ec96553_3747_1_5092 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_762 g T

@[reducible] noncomputable def ec96553_3747_1_5094 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_322 g T

@[reducible] noncomputable def ec96553_3747_1_5095 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_159 g T

@[reducible] noncomputable def ec96553_3747_1_5099 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_1112 g T

@[reducible] noncomputable def ec96553_3747_1_5104 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_159 g T

@[reducible] noncomputable def ec96553_3747_1_5105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_762 g T

@[reducible] noncomputable def ec96553_3747_1_5106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_1331 g T

@[reducible] noncomputable def ec96553_3747_1_5107 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_819 g T

@[reducible] noncomputable def ec96553_3747_1_5108 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_585 g T

@[reducible] noncomputable def ec96553_3747_1_5115 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_541 g T a

@[reducible] noncomputable def ec96553_3747_1_5116 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_1191 g T a

@[reducible] noncomputable def ec96553_3747_1_5123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_800 g T a

@[reducible] noncomputable def ec96553_3747_1_5128 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_5108 g T

@[reducible] noncomputable def ec96553_3747_1_5129 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_5107 g T

@[reducible] noncomputable def ec96553_3747_1_5130 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_5104 g T

@[reducible] noncomputable def ec96553_3747_1_5131 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_3747_1_5105 g T

@[reducible] noncomputable def ec96553_3747_1_5139 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5123 g T a

@[reducible] noncomputable def ec96553_3747_1_5140 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_3747_1_5115 g T a

@[reducible] noncomputable def ec96553_4398_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_1 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g a

@[reducible] noncomputable def ec96553_4398_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_7 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606261690728444) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) (nat_lit 1)

@[reducible] noncomputable def ec96553_4398_1_31 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_4398_1_40 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec96553_4398_1_44 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) ec96553_4398_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec96553_4398_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) ec96553_4398_1_10

@[reducible] noncomputable def ec96553_4398_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) ec96553_4398_1_18

@[reducible] noncomputable def ec96553_4398_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec96553_4398_1_23

@[reducible] noncomputable def ec96553_4398_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_20

@[reducible] noncomputable def ec96553_4398_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec96553_4398_1_10

@[reducible] noncomputable def ec96553_4398_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) ec96553_4398_1_9

@[reducible] noncomputable def ec96553_4398_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_4398_1_16

@[reducible] noncomputable def ec96553_4398_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec96553_4398_1_29

@[reducible] noncomputable def ec96553_4398_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_4398_1_15

@[reducible] noncomputable def ec96553_4398_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) ec96553_4398_1_4

@[reducible] noncomputable def ec96553_4398_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec96553_4398_1_12

@[reducible] noncomputable def ec96553_4398_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_4398_1_28

@[reducible] noncomputable def ec96553_4398_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec96553_4398_1_2

@[reducible] noncomputable def ec96553_4398_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec96553_4398_1_25

@[reducible] noncomputable def ec96553_4398_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec96553_4398_1_3

@[reducible] noncomputable def ec96553_4398_1_64 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 68719476736) (ec96553_4398_1_1 g a)

@[reducible] noncomputable def ec96553_4398_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec96553_4398_1_13

@[reducible] noncomputable def ec96553_4398_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec96553_4398_1_0

@[reducible] noncomputable def ec96553_4398_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) ec96553_4398_1_19

@[reducible] noncomputable def ec96553_4398_1_68 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_1 g a)

@[reducible] noncomputable def ec96553_4398_1_69 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec96553_4398_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec96553_4398_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec96553_4398_1_23

@[reducible] noncomputable def ec96553_4398_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606261690728444) ec96553_4398_1_11

@[reducible] noncomputable def ec96553_4398_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_14

@[reducible] noncomputable def ec96553_4398_1_80 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec96553_4398_1_40 g)

@[reducible] noncomputable def ec96553_4398_1_82 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_4398_1_31 g)

@[reducible] noncomputable def ec96553_4398_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec96553_4398_1_40 g)

@[reducible] noncomputable def ec96553_4398_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec96553_4398_1_65

@[reducible] noncomputable def ec96553_4398_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_71

@[reducible] noncomputable def ec96553_4398_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_4398_1_57

@[reducible] noncomputable def ec96553_4398_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_4398_1_60

@[reducible] noncomputable def ec96553_4398_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec96553_4398_1_55

@[reducible] noncomputable def ec96553_4398_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec96553_4398_1_62

@[reducible] noncomputable def ec96553_4398_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) ec96553_4398_1_58

@[reducible] noncomputable def ec96553_4398_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec96553_4398_1_49

@[reducible] noncomputable def ec96553_4398_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec96553_4398_1_66

@[reducible] noncomputable def ec96553_4398_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) ec96553_4398_1_51

@[reducible] noncomputable def ec96553_4398_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_47

@[reducible] noncomputable def ec96553_4398_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) ec96553_4398_1_67

@[reducible] noncomputable def ec96553_4398_1_105 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec96553_4398_1_55 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec96553_4398_1_55) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) ec96553_4398_1_55

@[reducible] noncomputable def ec96553_4398_1_106 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_4398_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_4398_1_57) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec96553_4398_1_57

@[reducible] noncomputable def ec96553_4398_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_4398_1_52

@[reducible] noncomputable def ec96553_4398_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec96553_4398_1_59

@[reducible] noncomputable def ec96553_4398_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec96553_4398_1_46

@[reducible] noncomputable def ec96553_4398_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec96553_4398_1_61

@[reducible] noncomputable def ec96553_4398_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) ec96553_4398_1_45

@[reducible] noncomputable def ec96553_4398_1_123 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec96553_4398_1_1 g a) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec96553_4398_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec96553_4398_1_89

@[reducible] noncomputable def ec96553_4398_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec96553_4398_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec96553_4398_1_91

@[reducible] noncomputable def ec96553_4398_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) ec96553_4398_1_114

@[reducible] noncomputable def ec96553_4398_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) ec96553_4398_1_94 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 212628) ec96553_4398_1_94

@[reducible] noncomputable def ec96553_4398_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_4398_1_93

@[reducible] noncomputable def ec96553_4398_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_100

@[reducible] noncomputable def ec96553_4398_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) ec96553_4398_1_102

@[reducible] noncomputable def ec96553_4398_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) ec96553_4398_1_99

@[reducible] noncomputable def ec96553_4398_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) ec96553_4398_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9524) ec96553_4398_1_97

@[reducible] noncomputable def ec96553_4398_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) ec96553_4398_1_96

@[reducible] noncomputable def ec96553_4398_1_204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec96553_4398_1_1 g a)

@[reducible] noncomputable def ec96553_4398_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216724) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216724))

@[reducible] noncomputable def ec96553_4398_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec96553_4398_1_7 ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec96553_4398_1_223 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856))

@[reducible] noncomputable def ec96553_4398_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348449143727040986624274529872812932333568) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348449143727040986624274529872812932333568) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348449143727040986624274529872812932333568))

@[reducible] noncomputable def ec96553_4398_1_227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9780))

@[reducible] noncomputable def ec96553_4398_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

@[reducible] noncomputable def ec96553_4398_1_231 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606261690728444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606261690728444) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606261690728444) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070602400912917606261690728444))

@[reducible] noncomputable def ec96553_4398_1_232 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec96553_4398_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10036) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10036))

@[reducible] noncomputable def ec96553_4398_1_245 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_175

@[reducible] noncomputable def ec96553_4398_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18996) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18996))

@[reducible] noncomputable def ec96553_4398_1_249 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012))

@[reducible] noncomputable def ec96553_4398_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec96553_4398_1_253 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572))

@[reducible] noncomputable def ec96553_4398_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9524))

@[reducible] noncomputable def ec96553_4398_1_259 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512))

@[reducible] noncomputable def ec96553_4398_1_262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4584560))

@[reducible] noncomputable def ec96553_4398_1_273 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606811446542336) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070602400912917606811446542336))

@[reducible] noncomputable def ec96553_4398_1_275 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628))

@[reducible] noncomputable def ec96553_4398_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_245

@[reducible] noncomputable def ec96553_4398_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_294

@[reducible] noncomputable def ec96553_4398_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_334

@[reducible] noncomputable def ec96553_4398_1_374 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_39 (@instHMul.{0} Real (@MulOne.toMul.{0} Real (@MulOneClass.toMulOne.{0} Real (@Monoid.toMulOneClass.{0} Real Real.instMonoid)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_4398_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_361

@[reducible] noncomputable def ec96553_4398_1_383 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_278 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_4398_1_43

@[reducible] noncomputable def ec96553_4398_1_385 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606261690728444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606261690728444) ec96553_4398_1_11) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606261690728444) ec96553_4398_1_11 (ec96553_4398_1_1 g a) ec96553_4398_1_231

@[reducible] noncomputable def ec96553_4398_1_387 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) ec96553_4398_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606811446542336) ec96553_4398_1_9 (ec96553_4398_1_1 g a) ec96553_4398_1_273

@[reducible] noncomputable def ec96553_4398_1_391 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348449143727040986624274529872812932333568) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_14) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_14 (ec96553_4398_1_1 g a) ec96553_4398_1_225

@[reducible] noncomputable def ec96553_4398_1_394 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_278 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_54

@[reducible] noncomputable def ec96553_4398_1_395 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_4398_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec96553_4398_1_16 ec96553_4398_1_35 ec96553_4398_1_252

@[reducible] noncomputable def ec96553_4398_1_396 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec96553_4398_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 212628) ec96553_4398_1_29 (ec96553_4398_1_31 g) ec96553_4398_1_275

@[reducible] noncomputable def ec96553_4398_1_397 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec96553_4398_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec96553_4398_1_2 ec96553_4398_1_33 ec96553_4398_1_259

@[reducible] noncomputable def ec96553_4398_1_398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_20 ec96553_4398_1_35 ec96553_4398_1_262

@[reducible] noncomputable def ec96553_4398_1_399 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_4398_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec96553_4398_1_28 ec96553_4398_1_35 ec96553_4398_1_253

@[reducible] noncomputable def ec96553_4398_1_400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec96553_4398_1_23) :=
  ec96553_4398_1_69 ec96553_4398_1_34 ec96553_4398_1_222

@[reducible] noncomputable def ec96553_4398_1_402 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_394 g)

@[reducible] noncomputable def ec96553_4398_1_403 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_381

@[reducible] noncomputable def ec96553_4398_1_412 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_4398_1_402 g)

@[reducible] noncomputable def ec96553_4398_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_403

@[reducible] noncomputable def ec96553_4398_1_417 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) ec96553_4398_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18996) ec96553_4398_1_19 ec96553_4398_1_145 ec96553_4398_1_248

@[reducible] noncomputable def ec96553_4398_1_419 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) ec96553_4398_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216724) ec96553_4398_1_18 ec96553_4398_1_145 ec96553_4398_1_217

@[reducible] noncomputable def ec96553_4398_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_416

@[reducible] noncomputable def ec96553_4398_1_440 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a)

@[reducible] noncomputable def ec96553_4398_1_458 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_101 ec96553_4398_1_393 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec96553_4398_1_476 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec96553_4398_1_101 (ec96553_4398_1_383 g) (ec96553_4398_1_32 T)

@[reducible] noncomputable def ec96553_4398_1_479 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_458 g)

@[reducible] noncomputable def ec96553_4398_1_483 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_4398_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec96553_4398_1_60 ec96553_4398_1_37 ec96553_4398_1_399

@[reducible] noncomputable def ec96553_4398_1_485 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) ec96553_4398_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) ec96553_4398_1_61 ec96553_4398_1_38 ec96553_4398_1_397

@[reducible] noncomputable def ec96553_4398_1_486 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec96553_4398_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec96553_4398_1_46 ec96553_4398_1_35 ec96553_4398_1_400

@[reducible] noncomputable def ec96553_4398_1_487 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_21 (ec96553_4398_1_458 g)

@[reducible] noncomputable def ec96553_4398_1_490 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec96553_4398_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec96553_4398_1_52 ec96553_4398_1_36 ec96553_4398_1_395

@[reducible] noncomputable def ec96553_4398_1_497 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec96553_4398_1_479 g)

@[reducible] noncomputable def ec96553_4398_1_503 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_487 g)

@[reducible] noncomputable def ec96553_4398_1_510 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_7 (ec96553_4398_1_458 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec96553_4398_1_516 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec96553_4398_1_503 g)

@[reducible] noncomputable def ec96553_4398_1_519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec96553_4398_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec96553_4398_1_0 ec96553_4398_1_401 ec96553_4398_1_228

@[reducible] noncomputable def ec96553_4398_1_521 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec96553_4398_1_25) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) ec96553_4398_1_25 (ec96553_4398_1_402 g) ec96553_4398_1_223

@[reducible] noncomputable def ec96553_4398_1_529 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec96553_4398_1_23) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_69 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec96553_4398_1_510 g)

@[reducible] noncomputable def ec96553_4398_1_536 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486

@[reducible] noncomputable def ec96553_4398_1_539 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490

@[reducible] noncomputable def ec96553_4398_1_540 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) ec96553_4398_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec96553_4398_1_49) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9524) ec96553_4398_1_49 (ec96553_4398_1_503 g)

@[reducible] noncomputable def ec96553_4398_1_542 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec96553_4398_1_113 ec96553_4398_1_485

@[reducible] noncomputable def ec96553_4398_1_544 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_204 g a (ec96553_4398_1_153 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec96553_4398_1_380)

@[reducible] noncomputable def ec96553_4398_1_553 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_153 ec96553_4398_1_83 (ec96553_4398_1_458 g)

@[reducible] noncomputable def ec96553_4398_1_554 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) ec96553_4398_1_93) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) ec96553_4398_1_93 ec96553_4398_1_33 ec96553_4398_1_483

@[reducible] noncomputable def ec96553_4398_1_555 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_101 ec96553_4398_1_83 (ec96553_4398_1_487 g)

@[reducible] noncomputable def ec96553_4398_1_559 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec96553_4398_1_10) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_44 (ec96553_4398_1_479 g) ec96553_4398_1_256

@[reducible] noncomputable def ec96553_4398_1_560 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec96553_4398_1_13) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) ec96553_4398_1_13 (ec96553_4398_1_479 g) ec96553_4398_1_227

@[reducible] noncomputable def ec96553_4398_1_561 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_555 g)

@[reducible] noncomputable def ec96553_4398_1_570 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g)

@[reducible] noncomputable def ec96553_4398_1_571 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec96553_4398_1_66) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec96553_4398_1_66 ec96553_4398_1_38 ec96553_4398_1_519

@[reducible] noncomputable def ec96553_4398_1_572 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_47 ec96553_4398_1_401 ec96553_4398_1_398

@[reducible] noncomputable def ec96553_4398_1_573 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 875856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 875856) ec96553_4398_1_62) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 875856) ec96553_4398_1_62 (ec96553_4398_1_40 g) (ec96553_4398_1_521 g)

@[reducible] noncomputable def ec96553_4398_1_574 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec96553_4398_1_561 g)

@[reducible] noncomputable def ec96553_4398_1_575 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec96553_4398_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_105 (ec96553_4398_1_402 g) (ec96553_4398_1_396 g)

@[reducible] noncomputable def ec96553_4398_1_577 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_101 (ec96553_4398_1_544 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec96553_4398_1_587 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) ec96553_4398_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216724) ec96553_4398_1_45 ec96553_4398_1_401 ec96553_4398_1_419

@[reducible] noncomputable def ec96553_4398_1_589 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec96553_4398_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec96553_4398_1_3 ec96553_4398_1_518 ec96553_4398_1_232

@[reducible] noncomputable def ec96553_4398_1_590 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) ec96553_4398_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18996) ec96553_4398_1_67 ec96553_4398_1_401 ec96553_4398_1_417

@[reducible] noncomputable def ec96553_4398_1_591 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_4398_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) ec96553_4398_1_15 ec96553_4398_1_523 ec96553_4398_1_249

@[reducible] noncomputable def ec96553_4398_1_592 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec96553_4398_1_172 ec96553_4398_1_554

@[reducible] noncomputable def ec96553_4398_1_605 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_169 (ec96553_4398_1_575 g)

@[reducible] noncomputable def ec96553_4398_1_606 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g)

@[reducible] noncomputable def ec96553_4398_1_609 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec96553_4398_1_98 ec96553_4398_1_571

@[reducible] noncomputable def ec96553_4398_1_617 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec96553_4398_1_65) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) ec96553_4398_1_65 ec96553_4398_1_34 (ec96553_4398_1_560 g)

@[reducible] noncomputable def ec96553_4398_1_627 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec96553_4398_1_63 ec96553_4398_1_589

@[reducible] noncomputable def ec96553_4398_1_632 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ ec96553_4398_1_101 (ec96553_4398_1_577 g a) (ec96553_4398_1_32 T)

@[reducible] noncomputable def ec96553_4398_1_636 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_100) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_100 (ec96553_4398_1_68 g a) ec96553_4398_1_572

@[reducible] noncomputable def ec96553_4398_1_638 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec96553_4398_1_10) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_44 (ec96553_4398_1_561 g) ec96553_4398_1_256

@[reducible] noncomputable def ec96553_4398_1_641 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_4398_1_57) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_106 (ec96553_4398_1_40 g) ec96553_4398_1_591

@[reducible] noncomputable def ec96553_4398_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) ec96553_4398_1_57) :=
  ec96553_4398_1_106 ec96553_4398_1_37 ec96553_4398_1_591

@[reducible] noncomputable def ec96553_4398_1_646 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9780) ec96553_4398_1_89) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9780) ec96553_4398_1_89 (ec96553_4398_1_40 g) (ec96553_4398_1_617 g)

@[reducible] noncomputable def ec96553_4398_1_647 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_153 (ec96553_4398_1_553 g) ec96553_4398_1_380

@[reducible] noncomputable def ec96553_4398_1_648 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_101 (ec96553_4398_1_553 g) ec96553_4398_1_407

@[reducible] noncomputable def ec96553_4398_1_649 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_648 g)

@[reducible] noncomputable def ec96553_4398_1_652 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 68719476736) (ec96553_4398_1_648 g)

@[reducible] noncomputable def ec96553_4398_1_657 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_159 (ec96553_4398_1_641 g)

@[reducible] noncomputable def ec96553_4398_1_659 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec96553_4398_1_159 ec96553_4398_1_642

@[reducible] noncomputable def ec96553_4398_1_667 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_4398_1_1 g a) (ec96553_4398_1_648 g)

@[reducible] noncomputable def ec96553_4398_1_668 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec96553_4398_1_649 g)

@[reducible] noncomputable def ec96553_4398_1_677 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_204 g a (ec96553_4398_1_647 g)

@[reducible] noncomputable def ec96553_4398_1_681 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g)

@[reducible] noncomputable def ec96553_4398_1_690 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_677 g a)

@[reducible] noncomputable def ec96553_4398_1_696 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec96553_4398_1_690 g a)

@[reducible] noncomputable def ec96553_4398_1_697 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec96553_4398_1_49) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_540 g (ec96553_4398_1_559 g)

@[reducible] noncomputable def ec96553_4398_1_701 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) ec96553_4398_1_4) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10036) ec96553_4398_1_4 (ec96553_4398_1_649 g) ec96553_4398_1_236

@[reducible] noncomputable def ec96553_4398_1_703 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec96553_4398_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec96553_4398_1_12 (ec96553_4398_1_677 g a) (ec96553_4398_1_123 g a)

@[reducible] noncomputable def ec96553_4398_1_704 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_194 (ec96553_4398_1_697 g)

@[reducible] noncomputable def ec96553_4398_1_711 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 348449143727040986624274529872812932333568) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_71) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_71 (ec96553_4398_1_648 g) (ec96553_4398_1_391 g a)

@[reducible] noncomputable def ec96553_4398_1_712 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_4398_1_649 g) ec96553_4398_1_411

@[reducible] noncomputable def ec96553_4398_1_715 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9524) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9524) ec96553_4398_1_49) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_540 g (ec96553_4398_1_638 g)

@[reducible] noncomputable def ec96553_4398_1_717 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) ec96553_4398_1_51) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606811446542336) ec96553_4398_1_51 (ec96553_4398_1_677 g a) (ec96553_4398_1_387 g a)

@[reducible] noncomputable def ec96553_4398_1_722 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a)

@[reducible] noncomputable def ec96553_4398_1_731 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 212628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 212628) ec96553_4398_1_55) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_105 (ec96553_4398_1_690 g a) (ec96553_4398_1_396 g)

@[reducible] noncomputable def ec96553_4398_1_733 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_194 (ec96553_4398_1_715 g)

@[reducible] noncomputable def ec96553_4398_1_734 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_175) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_175 ec96553_4398_1_523 (ec96553_4398_1_636 g a)

@[reducible] noncomputable def ec96553_4398_1_745 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_169 (ec96553_4398_1_731 g a)

@[reducible] noncomputable def ec96553_4398_1_752 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_245) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_245 (ec96553_4398_1_31 g) (ec96553_4398_1_734 g a)

@[reducible] noncomputable def ec96553_4398_1_754 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18996) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18996) ec96553_4398_1_102) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18996) ec96553_4398_1_102 (ec96553_4398_1_649 g) ec96553_4398_1_590

@[reducible] noncomputable def ec96553_4398_1_755 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) ec96553_4398_1_58) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10036) ec96553_4398_1_58 (ec96553_4398_1_561 g) (ec96553_4398_1_701 g)

@[reducible] noncomputable def ec96553_4398_1_756 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 216724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 216724) ec96553_4398_1_114) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 216724) ec96553_4398_1_114 (ec96553_4398_1_690 g a) ec96553_4398_1_587

@[reducible] noncomputable def ec96553_4398_1_760 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g)

@[reducible] noncomputable def ec96553_4398_1_772 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a)

@[reducible] noncomputable def ec96553_4398_1_775 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10036) ec96553_4398_1_96) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10036) ec96553_4398_1_96 ec96553_4398_1_36 (ec96553_4398_1_755 g)

@[reducible] noncomputable def ec96553_4398_1_790 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g)

@[reducible] noncomputable def ec96553_4398_1_798 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec96553_4398_1_59) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec96553_4398_1_59 (ec96553_4398_1_648 g) (ec96553_4398_1_703 g a)

@[reducible] noncomputable def ec96553_4398_1_804 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a)

@[reducible] noncomputable def ec96553_4398_1_805 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) ec96553_4398_1_99) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5070602400912917606811446542336) ec96553_4398_1_99 (ec96553_4398_1_648 g) (ec96553_4398_1_717 g a)

@[reducible] noncomputable def ec96553_4398_1_808 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a)

@[reducible] noncomputable def ec96553_4398_1_819 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_294) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_294 (ec96553_4398_1_690 g a) (ec96553_4398_1_752 g a)

@[reducible] noncomputable def ec96553_4398_1_826 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_334) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_334 (ec96553_4398_1_402 g) (ec96553_4398_1_819 g a)

@[reducible] noncomputable def ec96553_4398_1_828 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_361) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_361 (ec96553_4398_1_40 g) (ec96553_4398_1_826 g a)

@[reducible] noncomputable def ec96553_4398_1_831 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_381) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_381 ec96553_4398_1_37 (ec96553_4398_1_828 g a)

@[reducible] noncomputable def ec96553_4398_1_836 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_403) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_403 ec96553_4398_1_33 (ec96553_4398_1_831 g a)

@[reducible] noncomputable def ec96553_4398_1_840 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4584560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4584560) ec96553_4398_1_416) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4584560) ec96553_4398_1_416 ec96553_4398_1_38 (ec96553_4398_1_836 g a)

@[reducible] noncomputable def ec96553_4398_1_844 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a)

@[reducible] noncomputable def ec96553_4398_1_979 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_690 g a

@[reducible] noncomputable def ec96553_4398_1_982 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_1 g a

@[reducible] noncomputable def ec96553_4398_1_983 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_68 g a

@[reducible] noncomputable def ec96553_4398_1_986 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_440 g a

@[reducible] noncomputable def ec96553_4398_1_990 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_667 g a

@[reducible] noncomputable def ec96553_4398_1_993 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_64 g a

@[reducible] noncomputable def ec96553_4398_1_994 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_696 g a

@[reducible] noncomputable def ec96553_4398_1_996 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_804 g a

@[reducible] noncomputable def ec96553_4398_1_998 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_808 g a

@[reducible] noncomputable def ec96553_4398_1_1001 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_677 g a

@[reducible] noncomputable def ec96553_4398_1_1002 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_745 g a

@[reducible] noncomputable def ec96553_4398_1_1008 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5070602400912917606811446542336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5070602400912917606811446542336) ec96553_4398_1_9) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_387 g a

@[reducible] noncomputable def ec96553_4398_1_1009 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_123 g a

@[reducible] noncomputable def ec96553_4398_1_1015 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_772 g a

@[reducible] noncomputable def ec96553_4398_1_1019 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec96553_4398_1_12) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_703 g a

@[reducible] noncomputable def ec96553_4398_1_1027 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_722 g a

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_FullProbeCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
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

section
variable (p : ℕ)

def base : WP g.σ g.s (ZMod p) := aeval (fun i ↦ X (i, 0)) g.m₀

end

@[reducible] noncomputable def ec73979_1394_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_7 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec73979_1394_1_19 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate g Bool.false

@[reducible] noncomputable def ec73979_1394_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec73979_1394_1_41 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.rho (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec73979_1394_1_54 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec73979_1394_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec73979_1394_1_29

@[reducible] noncomputable def ec73979_1394_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_2

@[reducible] noncomputable def ec73979_1394_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73979_1394_1_5

@[reducible] noncomputable def ec73979_1394_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_61

@[reducible] noncomputable def ec73979_1394_1_83 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec73979_1394_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_76

@[reducible] noncomputable def ec73979_1394_1_101 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_78 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)

@[reducible] noncomputable def ec73979_1394_1_103 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec73979_1394_1_71 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec73979_1394_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_92

@[reducible] noncomputable def ec73979_1394_1_106 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_75 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec73979_1394_1_124 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_75 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec73979_1394_1_44 P)

@[reducible] noncomputable def ec73979_1394_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_105

@[reducible] noncomputable def ec73979_1394_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_126

@[reducible] noncomputable def ec73979_1394_1_141 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_75 ec73979_1394_1_89 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec73979_1394_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_136

@[reducible] noncomputable def ec73979_1394_1_146 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_143

@[reducible] noncomputable def ec73979_1394_1_147 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_141 g)

@[reducible] noncomputable def ec73979_1394_1_156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_118 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_66

@[reducible] noncomputable def ec73979_1394_1_158 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_27 (ec73979_1394_1_141 g)

@[reducible] noncomputable def ec73979_1394_1_159 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_75 (ec73979_1394_1_101 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec73979_1394_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_146

@[reducible] noncomputable def ec73979_1394_1_164 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_156 g)

@[reducible] noncomputable def ec73979_1394_1_165 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_158 g)

@[reducible] noncomputable def ec73979_1394_1_166 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_75 (ec73979_1394_1_106 g) (ec73979_1394_1_44 P)

@[reducible] noncomputable def ec73979_1394_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_162

@[reducible] noncomputable def ec73979_1394_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_168

@[reducible] noncomputable def ec73979_1394_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_170

@[reducible] noncomputable def ec73979_1394_1_178 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_75 ec73979_1394_1_155 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec73979_1394_1_179 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_49 (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real ec73979_1394_1_40)) (ec73979_1394_1_124 g P) (ec73979_1394_1_53 T)

@[reducible] noncomputable def ec73979_1394_1_181 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec73979_1394_1_29) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec73979_1394_1_29 (ec73979_1394_1_141 g) (ec73979_1394_1_83 g)

@[reducible] noncomputable def ec73979_1394_1_182 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_174 (ec73979_1394_1_41 g)

@[reducible] noncomputable def ec73979_1394_1_183 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_75 ec73979_1394_1_150 (ec73979_1394_1_41 g)

@[reducible] noncomputable def ec73979_1394_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_176

@[reducible] noncomputable def ec73979_1394_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_184

@[reducible] noncomputable def ec73979_1394_1_189 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_130 (ec73979_1394_1_141 g)

@[reducible] noncomputable def ec73979_1394_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_188

@[reducible] noncomputable def ec73979_1394_1_192 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_104 T (ec73979_1394_1_166 g P)

@[reducible] noncomputable def ec73979_1394_1_193 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_122 (ec73979_1394_1_158 g)

@[reducible] noncomputable def ec73979_1394_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_191

@[reducible] noncomputable def ec73979_1394_1_196 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_193 g)

@[reducible] noncomputable def ec73979_1394_1_200 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec73979_1394_1_58 (ec73979_1394_1_181 g)

@[reducible] noncomputable def ec73979_1394_1_201 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_118 (ec73979_1394_1_156 g) ec73979_1394_1_57

@[reducible] noncomputable def ec73979_1394_1_203 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_75 (ec73979_1394_1_178 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)

@[reducible] noncomputable def ec73979_1394_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_195

@[reducible] noncomputable def ec73979_1394_1_206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_75 (ec73979_1394_1_182 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec73979_1394_1_208 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_201 g)

@[reducible] noncomputable def ec73979_1394_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_204

@[reducible] noncomputable def ec73979_1394_1_212 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ @ec73979_1394_1_49 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec73979_1394_1_179 g P T)

@[reducible] noncomputable def ec73979_1394_1_213 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_27 (ec73979_1394_1_201 g)

@[reducible] noncomputable def ec73979_1394_1_216 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_1394_1_75 (ec73979_1394_1_183 g) (ec73979_1394_1_53 T)

@[reducible] noncomputable def ec73979_1394_1_218 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) (nat_lit 1) (ec73979_1394_1_196 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 232720))

@[reducible] noncomputable def ec73979_1394_1_221 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_212 g P T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g)

@[reducible] noncomputable def ec73979_1394_1_222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_213 g)

@[reducible] noncomputable def ec73979_1394_1_224 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_75 (ec73979_1394_1_159 g) (ec73979_1394_1_134 P T)

@[reducible] noncomputable def ec73979_1394_1_225 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_121 (ec73979_1394_1_137 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.low g) ec73979_1394_1_116)

@[reducible] noncomputable def ec73979_1394_1_226 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_121 (ec73979_1394_1_137 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.margin g) ec73979_1394_1_116)

@[reducible] noncomputable def ec73979_1394_1_227 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_121 (ec73979_1394_1_137 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec73979_1394_1_116)

@[reducible] noncomputable def ec73979_1394_1_230 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_121 (ec73979_1394_1_137 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec73979_1394_1_116)

@[reducible] noncomputable def ec73979_1394_1_231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_121 (ec73979_1394_1_137 (ec73979_1394_1_41 g) ec73979_1394_1_116)

@[reducible] noncomputable def ec73979_1394_1_241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_75 (ec73979_1394_1_203 g) (ec73979_1394_1_44 P)

@[reducible] noncomputable def ec73979_1394_1_244 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_130 (ec73979_1394_1_201 g)

@[reducible] noncomputable def ec73979_1394_1_246 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_2) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_2 ec73979_1394_1_71 (ec73979_1394_1_218 g)

@[reducible] noncomputable def ec73979_1394_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec73979_1394_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec73979_1394_1_5 ec73979_1394_1_198 ec73979_1394_1_103

@[reducible] noncomputable def ec73979_1394_1_249 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_122 (ec73979_1394_1_213 g)

@[reducible] noncomputable def ec73979_1394_1_252 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_230 g ec73979_1394_1_98

@[reducible] noncomputable def ec73979_1394_1_253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_226 g ec73979_1394_1_99

@[reducible] noncomputable def ec73979_1394_1_256 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_249 g)

@[reducible] noncomputable def ec73979_1394_1_257 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_225 g ec73979_1394_1_108

@[reducible] noncomputable def ec73979_1394_1_258 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_226 g ec73979_1394_1_108

@[reducible] noncomputable def ec73979_1394_1_259 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_230 g ec73979_1394_1_119

@[reducible] noncomputable def ec73979_1394_1_260 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_230 g ec73979_1394_1_108

@[reducible] noncomputable def ec73979_1394_1_261 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_227 g ec73979_1394_1_108

@[reducible] noncomputable def ec73979_1394_1_265 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_230 g ec73979_1394_1_110

@[reducible] noncomputable def ec73979_1394_1_266 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_231 g ec73979_1394_1_111

@[reducible] noncomputable def ec73979_1394_1_267 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_231 g ec73979_1394_1_108

@[reducible] noncomputable def ec73979_1394_1_268 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_231 g ec73979_1394_1_119

@[reducible] noncomputable def ec73979_1394_1_269 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec73979_1394_1_261 g)

@[reducible] noncomputable def ec73979_1394_1_270 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec73979_1394_1_258 g)

@[reducible] noncomputable def ec73979_1394_1_272 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec73979_1394_1_257 g)

@[reducible] noncomputable def ec73979_1394_1_274 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec73979_1394_1_260 g)

@[reducible] noncomputable def ec73979_1394_1_277 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} Real (ec73979_1394_1_267 g)

@[reducible] noncomputable def ec73979_1394_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec73979_1394_1_63 ec73979_1394_1_248

@[reducible] noncomputable def ec73979_1394_1_300 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_257 g)

@[reducible] noncomputable def ec73979_1394_1_306 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_31 (ec73979_1394_1_75 (ec73979_1394_1_174 (ec73979_1394_1_130 (ec73979_1394_1_118 (ec73979_1394_1_7 g) ec73979_1394_1_57))) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g))

@[reducible] noncomputable def ec73979_1394_1_314 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_174 (ec73979_1394_1_244 g)

@[reducible] noncomputable def ec73979_1394_1_317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_212 g P T (ec73979_1394_1_206 g)

@[reducible] noncomputable def ec73979_1394_1_319 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_61) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_61 ec73979_1394_1_163 (ec73979_1394_1_246 g)

@[reducible] noncomputable def ec73979_1394_1_320 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_314 g)

@[reducible] noncomputable def ec73979_1394_1_321 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_265 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_322 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_300 g ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_323 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_258 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_324 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_260 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_325 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_261 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_326 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_267 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_327 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_266 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_328 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_268 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_339 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_75 (ec73979_1394_1_314 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec73979_1394_1_341 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec73979_1394_1_339 g)

@[reducible] noncomputable def ec73979_1394_1_345 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_76) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_76 ec73979_1394_1_50 (ec73979_1394_1_319 g)

@[reducible] noncomputable def ec73979_1394_1_346 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_75 (ec73979_1394_1_216 g T) (ec73979_1394_1_241 g P)

@[reducible] noncomputable def ec73979_1394_1_348 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_231 g (ec73979_1394_1_252 g)

@[reducible] noncomputable def ec73979_1394_1_350 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_227 g (ec73979_1394_1_258 g)

@[reducible] noncomputable def ec73979_1394_1_351 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_227 g (ec73979_1394_1_265 g)

@[reducible] noncomputable def ec73979_1394_1_352 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_227 g (ec73979_1394_1_264 P)

@[reducible] noncomputable def ec73979_1394_1_353 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_232 P (ec73979_1394_1_253 g)

@[reducible] noncomputable def ec73979_1394_1_354 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_225 g (ec73979_1394_1_261 g)

@[reducible] noncomputable def ec73979_1394_1_355 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_231 g (ec73979_1394_1_259 g)

@[reducible] noncomputable def ec73979_1394_1_357 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_232 P (ec73979_1394_1_265 g)

@[reducible] noncomputable def ec73979_1394_1_358 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_227 g (ec73979_1394_1_271 P)

@[reducible] noncomputable def ec73979_1394_1_359 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_232 P (ec73979_1394_1_258 g)

@[reducible] noncomputable def ec73979_1394_1_360 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_1394_1_235 T (ec73979_1394_1_266 g)

@[reducible] noncomputable def ec73979_1394_1_372 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_92) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_92 ec73979_1394_1_56 (ec73979_1394_1_345 g)

@[reducible] noncomputable def ec73979_1394_1_373 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_354 g)

@[reducible] noncomputable def ec73979_1394_1_378 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_350 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_380 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_351 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_381 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_373 g ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_383 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_125 (ec73979_1394_1_355 g) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_384 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_105) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_105 ec73979_1394_1_55 (ec73979_1394_1_372 g)

@[reducible] noncomputable def ec73979_1394_1_386 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_358 g P) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_392 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_360 g T) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_402 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_123 (ec73979_1394_1_224 g P T) (ec73979_1394_1_317 g P T)

@[reducible] noncomputable def ec73979_1394_1_405 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_78 (ec73979_1394_1_192 g P T) (ec73979_1394_1_346 g P T)

@[reducible] noncomputable def ec73979_1394_1_410 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_31 (ec73979_1394_1_405 g P T)

@[reducible] noncomputable def ec73979_1394_1_416 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_227 g (ec73979_1394_1_353 g P)

@[reducible] noncomputable def ec73979_1394_1_417 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_225 g (ec73979_1394_1_352 g P)

@[reducible] noncomputable def ec73979_1394_1_419 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_232 P (ec73979_1394_1_348 g)

@[reducible] noncomputable def ec73979_1394_1_422 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_227 g (ec73979_1394_1_357 g P)

@[reducible] noncomputable def ec73979_1394_1_423 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_225 g (ec73979_1394_1_358 g P)

@[reducible] noncomputable def ec73979_1394_1_424 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_227 g (ec73979_1394_1_359 g P)

@[reducible] noncomputable def ec73979_1394_1_426 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_232 P (ec73979_1394_1_355 g)

@[reducible] noncomputable def ec73979_1394_1_428 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_235 T (ec73979_1394_1_358 g P)

@[reducible] noncomputable def ec73979_1394_1_432 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_300 g (ec73979_1394_1_323 g)

@[reducible] noncomputable def ec73979_1394_1_441 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_422 g P) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_442 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_423 g P) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_443 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_428 g P T) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_450 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_227 g (ec73979_1394_1_419 g P)

@[reducible] noncomputable def ec73979_1394_1_452 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_235 T (ec73979_1394_1_417 g P)

@[reducible] noncomputable def ec73979_1394_1_453 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_235 T (ec73979_1394_1_416 g P)

@[reducible] noncomputable def ec73979_1394_1_455 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P : Nat) ↦ ec73979_1394_1_227 g (ec73979_1394_1_426 g P)

@[reducible] noncomputable def ec73979_1394_1_456 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_235 T (ec73979_1394_1_424 g P)

@[reducible] noncomputable def ec73979_1394_1_458 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_235 T (ec73979_1394_1_423 g P)

@[reducible] noncomputable def ec73979_1394_1_459 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_123 (ec73979_1394_1_405 g P T) (ec73979_1394_1_221 g P T)

@[reducible] noncomputable def ec73979_1394_1_465 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_458 g P T)

@[reducible] noncomputable def ec73979_1394_1_466 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_453 g P T) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_467 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_456 g P T) ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_468 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_465 g P T ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_472 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_126) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_126 (ec73979_1394_1_341 g) (ec73979_1394_1_384 g)

@[reducible] noncomputable def ec73979_1394_1_474 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_235 T (ec73979_1394_1_450 g P)

@[reducible] noncomputable def ec73979_1394_1_475 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_235 T (ec73979_1394_1_455 g P)

@[reducible] noncomputable def ec73979_1394_1_476 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_1394_1_373 g (ec73979_1394_1_378 g)

@[reducible] noncomputable def ec73979_1394_1_478 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_475 g P T)

@[reducible] noncomputable def ec73979_1394_1_479 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_478 g P T ec73979_1394_1_115

@[reducible] noncomputable def ec73979_1394_1_486 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_136) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_136 (ec73979_1394_1_320 g) (ec73979_1394_1_472 g)

@[reducible] noncomputable def ec73979_1394_1_488 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_143) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_143 (ec73979_1394_1_54 g) (ec73979_1394_1_486 g)

@[reducible] noncomputable def ec73979_1394_1_490 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_146) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_146 (ec73979_1394_1_165 g) (ec73979_1394_1_488 g)

@[reducible] noncomputable def ec73979_1394_1_493 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_465 g P T (ec73979_1394_1_467 g P T)

@[reducible] noncomputable def ec73979_1394_1_494 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_162) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_162 (ec73979_1394_1_147 g) (ec73979_1394_1_490 g)

@[reducible] noncomputable def ec73979_1394_1_496 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_125 (ec73979_1394_1_474 g P T) (ec73979_1394_1_466 g P T)

@[reducible] noncomputable def ec73979_1394_1_497 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_478 g P T (ec73979_1394_1_467 g P T)

@[reducible] noncomputable def ec73979_1394_1_498 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_465 g P T (ec73979_1394_1_479 g P T)

@[reducible] noncomputable def ec73979_1394_1_500 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_168) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_168 (ec73979_1394_1_256 g) (ec73979_1394_1_494 g)

@[reducible] noncomputable def ec73979_1394_1_501 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_170) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_170 ec73979_1394_1_52 (ec73979_1394_1_500 g)

@[reducible] noncomputable def ec73979_1394_1_504 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_176) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_176 ec73979_1394_1_45 (ec73979_1394_1_501 g)

@[reducible] noncomputable def ec73979_1394_1_505 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_184) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_184 (ec73979_1394_1_222 g) (ec73979_1394_1_504 g)

@[reducible] noncomputable def ec73979_1394_1_506 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (P T : Nat) ↦ ec73979_1394_1_465 g P T (ec73979_1394_1_497 g P T)

@[reducible] noncomputable def ec73979_1394_1_507 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_188) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_188 ec73979_1394_1_48 (ec73979_1394_1_505 g)

@[reducible] noncomputable def ec73979_1394_1_510 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_191) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_191 (ec73979_1394_1_208 g) (ec73979_1394_1_507 g)

@[reducible] noncomputable def ec73979_1394_1_519 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_195) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_195 (ec73979_1394_1_164 g) (ec73979_1394_1_510 g)

@[reducible] noncomputable def ec73979_1394_1_521 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 232720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 232720) ec73979_1394_1_204) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 232720) ec73979_1394_1_204 ec73979_1394_1_205 (ec73979_1394_1_519 g)

@[reducible] noncomputable def ec73979_1394_1_524 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 232720) ec73979_1394_1_211 (ec73979_1394_1_521 g)

variable {ι : Type}

@[reducible] noncomputable def ec73979_3284_1_6 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.Cstar (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec73979_3284_1_24 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.rho (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec73979_3284_1_25 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Nat → Nat :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) ↦ OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T

@[reducible] noncomputable def ec73979_3284_1_38 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.scale g)

@[reducible] noncomputable def ec73979_3284_1_48 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)

@[reducible] noncomputable def ec73979_3284_1_52 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int)

@[reducible] noncomputable def ec73979_3284_1_58 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → {p : Nat} → [@NeZero.{0} Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)] → [inst : Fact (Nat.Prime p)] → Real → Real → Real → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring → (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → Finset.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g → Int) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p inst))) → @OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p inst))) → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.HasAgreement (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)

@[reducible] noncomputable def ec73979_3284_1_61 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (R : Type) → [CommSemiring.{0} R] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.ABC.Witt.WP.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)

@[reducible] noncomputable def ec73979_3284_1_67 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.ABC.Witt.wt.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)

@[reducible] noncomputable def ec73979_3284_1_73 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Nat → Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.ABC.Witt.energy.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g)

@[reducible] noncomputable def ec73979_3284_1_78 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → AddMonoid.{0} (@Finsupp.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @Finsupp.instAddMonoid.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Nat Nat.instAddMonoid

@[reducible] noncomputable def ec73979_3284_1_82 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → Bool → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.q (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g)

@[reducible] noncomputable def ec73979_3284_1_85 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Bool → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.K (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g)

@[reducible] noncomputable def ec73979_3284_1_89 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → (R : Type) → [CommSemiring.{0} R] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)))

@[reducible] noncomputable def ec73979_3284_1_96 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → {B : Type} → [inst : CommSemiring.{0} Int] → [inst_1 : Semiring.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring)] → [inst_2 : Semiring.{0} B] → [inst_3 : @Algebra.{0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) inst inst_1] → [inst_4 : @Algebra.{0, 0} Int B inst inst_2] → FunLike.{1, 1, 1} (@AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) B inst inst_1 inst_2 inst_3 inst_4) (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) B :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @AlgHom.funLike.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring)

@[reducible] noncomputable def ec73979_3284_1_98 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → Real :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_85 g Bool.true

@[reducible] noncomputable def ec73979_3284_1_104 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → @MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec73979_3284_1_82 g Bool.false

@[reducible] noncomputable def ec73979_3284_1_105 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec73979_3284_1_106 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → {R : Type} → [inst : CommSemiring.{0} R] → (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)) → Real) → Real → @MvPolynomial.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g))) R inst → Prop :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ @OAI.NumberTheory.ABC.Witt.Deg.{0, 0} (Prod.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) (Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.s g)))

@[reducible] noncomputable def ec73979_3284_1_107 :
    (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) → (B : Type) → [inst : CommSemiring.{0} Int] → [inst_1 : Semiring.{0} (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring)] → [inst_2 : Semiring.{0} B] → [@Algebra.{0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring) inst inst_1] → [@Algebra.{0, 0} Int B inst inst_2] → Type :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ AlgHom.{0, 0, 0} Int (@MvPolynomial.{0, 0} (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Int Int.instCommSemiring)

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end


