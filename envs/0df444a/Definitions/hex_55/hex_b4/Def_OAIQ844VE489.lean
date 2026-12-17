-- Prove2me | Definitions.hex_55.hex_b4.Def_OAIQ844VE489
-- name    : OAIQ844VE489
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:24:37.385741+00:00
-- url     : https://prove2.me/theorems/55b477a3-2f48-5d23-b6f0-57b2a8622627
-- title:
--   Definitions bundle OAIQ844VE489 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 106 declarations of OpenAI's Lean: 78 definitions and 28 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1052`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1256`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1268`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_280`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_281`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_307`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_319`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_339`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_352`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_356`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_367`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_369`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_380`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_391`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_393`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_400`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_405`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_406`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_408`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_414`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_435`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_460`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_463`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_472`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_481`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_494`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_498`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_500`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_505`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_506`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_533`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_536`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_543`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_551`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_552` and 38 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE484` and `OAIQ844VE485` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE493`.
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
import Definitions.hex_ec.hex_17.Def_OAIQ844VE484
import Definitions.hex_94.hex_f0.Def_OAIQ844VE485

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_280 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_214

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_281 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_214

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_307 :
    Nat :=
  ec85815_4452_1_280 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_319 :
    Nat :=
  ec85815_4452_1_281 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_339 :
    Nat :=
  Nat.mul (nat_lit 7) ec85815_4452_1_307

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_352 :
    Nat :=
  ec85815_4452_1_280 ec85815_4452_1_28

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_356 :
    Nat :=
  ec85815_4452_1_281 ec85815_4452_1_28

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_367 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_307

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_369 :
    Nat :=
  Nat.mul (nat_lit 263925) ec85815_4452_1_319

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_380 :
    Nat :=
  ec85815_4452_1_281 ec85815_4452_1_77

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_391 :
    Nat :=
  Nat.add ec85815_4452_1_356 (nat_lit 0)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_393 :
    Nat :=
  ec85815_4452_1_280 ec85815_4452_1_77

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_400 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2610577)) ec85815_4452_1_367

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_405 :
    Nat :=
  ec85815_4452_1_280 ec85815_4452_1_170

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_406 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_4452_1_380

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_408 :
    Nat :=
  Nat.mul (nat_lit 64) ec85815_4452_1_393

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_414 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec85815_4452_1_391

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_435 :
    Nat :=
  Nat.mul (nat_lit 64) ec85815_4452_1_405

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_460 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_457

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_463 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_457

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_472 :
    Nat :=
  ec85815_4452_1_463 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_481 :
    Nat :=
  ec85815_4452_1_460 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_494 :
    Nat :=
  Nat.mul (nat_lit 70) ec85815_4452_1_472

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_498 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4452_1_472

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_500 :
    Nat :=
  ec85815_4452_1_460 ec85815_4452_1_2

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_505 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec85815_4452_1_481

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_506 :
    Nat :=
  ec85815_4452_1_463 ec85815_4452_1_2

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_533 :
    Nat :=
  ec85815_4452_1_463 ec85815_4452_1_64

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_536 :
    Nat :=
  ec85815_4452_1_460 ec85815_4452_1_64

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_543 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 92233720368547758079929)) ec85815_4452_1_498

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_551 :
    Nat :=
  ec85815_4452_1_463 ec85815_4452_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_552 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_533

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_557 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_536

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_581 :
    Nat :=
  Nat.add ec85815_4452_1_406 ec85815_4452_1_339

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_582 :
    Nat :=
  ec85815_4452_1_460 ec85815_4452_1_255

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_588 :
    Nat :=
  ec85815_4452_1_463 ec85815_4452_1_255

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_602 :
    Nat :=
  ec85815_4452_1_463 ec85815_4452_1_323

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_607 :
    Nat :=
  ec85815_4452_1_460 ec85815_4452_1_323

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_610 :
    Nat :=
  Nat.add ec85815_4452_1_369 ec85815_4452_1_435

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_618 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4095)) ec85815_4452_1_581

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_629 :
    Nat :=
  ec85815_4452_1_460 ec85815_4452_1_357

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_630 :
    Nat :=
  ec85815_4452_1_463 ec85815_4452_1_357

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_637 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4452_1_607

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_640 :
    Nat :=
  ec85815_4452_1_8 ec85815_4452_1_610

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_642 :
    Nat :=
  ec85815_4452_1_460 ec85815_4452_1_379

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_645 :
    Nat :=
  ec85815_4452_1_463 ec85815_4452_1_379

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_665 :
    Nat :=
  ec85815_4452_1_460 ec85815_4452_1_402

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_668 :
    Nat :=
  ec85815_4452_1_463 ec85815_4452_1_402

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_690 :
    Nat :=
  ec85815_4452_1_460 ec85815_4452_1_428

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_696 :
    Nat :=
  ec85815_4452_1_463 ec85815_4452_1_428

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_715 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_4452_1_690

omit hf hc in
theorem ec85815_4452_1_721 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654

omit hf hc in
theorem ec85815_4452_1_724 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_89 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654

omit hf hc in
theorem ec85815_4452_1_739 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4452_1_729

omit hf hc in
theorem ec85815_4452_1_742 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_729 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec85815_4452_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_4452_1_729

omit hf hc in
theorem ec85815_4452_1_787 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_732 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_732 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_76 d) :=
  fun (m : Nat) ↦ ec85815_4452_1_176 (ec85815_4452_1_732 m)

omit hf hc in
theorem ec85815_4452_1_789 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_732 m) ec85815_4452_1_76 (ec85815_4452_1_732 m) :=
  fun (m : Nat) ↦ ec85815_4452_1_177 (ec85815_4452_1_732 m)

omit hf hc in
theorem ec85815_4452_1_792 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_732 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_732 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_76 d) :=
  fun (m : Nat) ↦ ec85815_4452_1_129 (ec85815_4452_1_732 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_794 :
    Nat :=
  Nat.add ec85815_4452_1_640 ec85815_4452_1_400

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_799 :
    Nat :=
  Nat.add ec85815_4452_1_414 ec85815_4452_1_618

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_809 :
    Nat :=
  Nat.add ec85815_4452_1_557 ec85815_4452_1_494

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_812 :
    Nat :=
  Nat.add ec85815_4452_1_500 ec85815_4452_1_551

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_827 :
    Nat :=
  Nat.add ec85815_4452_1_505 ec85815_4452_1_588

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_837 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_812

omit hf hc in
theorem ec85815_4452_1_846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_166 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P)

omit hf hc in
theorem ec85815_4452_1_852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_166 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P)

omit hf hc in
theorem ec85815_4452_1_858 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_853 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_853 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_853 P)

omit hf hc in
theorem ec85815_4452_1_859 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_853 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_853 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_853 P)

omit hf hc in
theorem ec85815_4452_1_862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_853 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_853 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_853 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_864 :
    Nat :=
  ec85815_4452_1_6 ec85815_4452_1_827

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_893 :
    Nat :=
  Nat.add ec85815_4452_1_582 ec85815_4452_1_602

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_910 :
    Nat :=
  ec85815_4452_1_6 ec85815_4452_1_893

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_915 :
    Nat :=
  Nat.add ec85815_4452_1_715 ec85815_4452_1_506

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_929 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_915

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_931 :
    Nat :=
  Nat.add ec85815_4452_1_637 ec85815_4452_1_645

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_942 :
    Nat :=
  Nat.add ec85815_4452_1_629 ec85815_4452_1_668

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_947 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_931

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_952 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_942

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_961 :
    Nat :=
  Nat.add ec85815_4452_1_642 ec85815_4452_1_696

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_971 :
    Nat :=
  Nat.add ec85815_4452_1_665 ec85815_4452_1_696

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_975 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_961

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_982 :
    Nat :=
  ec85815_4452_1_41 ec85815_4452_1_971

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1052 :
    Nat :=
  Nat.add ec85815_4452_1_952 ec85815_4452_1_543

omit hf hc in
theorem ec85815_4452_1_1089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_175 (ec85815_4452_1_1084 P C f D)

omit hf hc in
theorem ec85815_4452_1_1090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_178 (ec85815_4452_1_1084 P C f D)

omit hf hc in
theorem ec85815_4452_1_1091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_145 (ec85815_4452_1_1084 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1100 :
    Nat :=
  Nat.add ec85815_4452_1_929 ec85815_4452_1_864

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1104 :
    Nat :=
  Nat.add ec85815_4452_1_837 ec85815_4452_1_947

omit hf hc in
theorem ec85815_4452_1_1110 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_732 m) ec85815_4452_1_37 (ec85815_4452_1_213 m) :=
  fun (m : Nat) ↦ ec85815_4452_1_181 (ec85815_4452_1_732 m) ec85815_4452_1_37 (ec85815_4452_1_567 m) (ec85815_4452_1_213 m) (ec85815_4452_1_789 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1119 :
    Nat :=
  Nat.add ec85815_4452_1_910 ec85815_4452_1_975

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1179 :
    Nat :=
  Nat.add ec85815_4452_1_809 ec85815_4452_1_1119

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1191 :
    Nat :=
  Nat.add ec85815_4452_1_982 ec85815_4452_1_1100

omit hf hc in
theorem ec85815_4452_1_1242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)

omit hf hc in
theorem ec85815_4452_1_1243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_457 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)

omit hf hc in
theorem ec85815_4452_1_1244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) d t_1 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)

omit hf hc in
theorem ec85815_4452_1_1245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_457 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)

omit hf hc in
theorem ec85815_4452_1_1246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_1241 P m t D)

omit hf hc in
theorem ec85815_4452_1_1247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_1241 P m t D)

omit hf hc in
theorem ec85815_4452_1_1248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1241 P m t D)

omit hf hc in
theorem ec85815_4452_1_1249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_1241 P m t D)

omit hf hc in
theorem ec85815_4452_1_1250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_1241 P m t D)

omit hf hc in
theorem ec85815_4452_1_1251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_1241 P m t D)

omit hf hc in
theorem ec85815_4452_1_1252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1241 P m t D) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_1241 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1256 :
    Nat :=
  Nat.add ec85815_4452_1_1052 ec85815_4452_1_1179

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1268 :
    Nat :=
  Nat.add ec85815_4452_1_1104 ec85815_4452_1_1191

omit hf hc in
theorem ec85815_4452_1_1283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) ec85815_4452_1_43 (ec85815_4452_1_930 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_153 (ec85815_4452_1_1084 P C f D) ec85815_4452_1_43 (ec85815_4452_1_708 P C f D) (ec85815_4452_1_930 P C f D) (ec85815_4452_1_1090 P C f D)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


