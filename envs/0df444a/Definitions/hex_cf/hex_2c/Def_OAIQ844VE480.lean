-- Prove2me | Definitions.hex_cf.hex_2c.Def_OAIQ844VE480
-- name    : OAIQ844VE480
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T01:31:28.040498+00:00
-- url     : https://prove2.me/theorems/cf2c52cf-7a63-58f8-ac03-89528404ec77
-- title:
--   Definitions bundle OAIQ844VE480 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 126 declarations of OpenAI's Lean: 27 definitions and 99 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4058_1_320`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_278`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_289`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_292`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_311`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_314`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_315`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_334`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_337`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_343`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_358`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_360`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_362`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_364`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_378`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_381`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_389`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_392`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_410`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_412`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_413`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4185_1_414`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE472`, `OAIQ844VE473`, `OAIQ844VE474` and `OAIQ844VE475` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE485`.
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
import Definitions.hex_40.hex_2d.Def_OAIQ844VE472
import Definitions.hex_dd.hex_09.Def_OAIQ844VE473
import Definitions.hex_74.hex_0b.Def_OAIQ844VE474
import Definitions.hex_41.hex_c1.Def_OAIQ844VE475

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_4058_1_320 :
    Nat :=
  Nat.add ec85815_4058_1_267 ec85815_4058_1_304

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_172 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4185_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_173 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_4185_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_179 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4516604784883466201842)) ec85815_4185_1_172

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_265 :
    Nat :=
  Nat.add ec85815_4185_1_188 ec85815_4185_1_173

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_278 :
    Nat :=
  Nat.add ec85815_4185_1_218 ec85815_4185_1_173

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_289 :
    Nat :=
  Nat.add ec85815_4185_1_216 ec85815_4185_1_213

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_292 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_289

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_311 :
    Nat :=
  Nat.add ec85815_4185_1_267 ec85815_4185_1_179

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_314 :
    Nat :=
  Nat.add ec85815_4185_1_197 ec85815_4185_1_265

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_315 :
    Nat :=
  ec85815_4185_1_10 ec85815_4185_1_314

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_334 :
    Nat :=
  Nat.add ec85815_4185_1_233 ec85815_4185_1_278

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_337 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_334

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_343 :
    Nat :=
  ec85815_4185_1_15 ec85815_4185_1_342

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_349 :
    Nat :=
  Nat.add ec85815_4185_1_296 ec85815_4185_1_292

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_358 :
    Nat :=
  Nat.add ec85815_4185_1_315 ec85815_4185_1_337

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_360 :
    Nat :=
  Nat.add ec85815_4185_1_311 ec85815_4185_1_341

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_362 :
    Nat :=
  Nat.add ec85815_4185_1_301 ec85815_4185_1_343

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_364 :
    Nat :=
  Nat.add ec85815_4185_1_295 ec85815_4185_1_349

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_378 :
    Nat :=
  Nat.add ec85815_4185_1_350 ec85815_4185_1_364

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_381 :
    Nat :=
  Nat.add ec85815_4185_1_358 ec85815_4185_1_362

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_389 :
    Nat :=
  Nat.add ec85815_4185_1_354 ec85815_4185_1_376

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_392 :
    Nat :=
  Nat.add ec85815_4185_1_360 ec85815_4185_1_380

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_410 :
    Nat :=
  Nat.add ec85815_4185_1_374 ec85815_4185_1_378

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_412 :
    Nat :=
  Nat.add ec85815_4185_1_381 ec85815_4185_1_389

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_413 :
    Nat :=
  Nat.add ec85815_4185_1_392 ec85815_4185_1_411

omit hf hc in
@[reducible] noncomputable def ec85815_4185_1_414 :
    Nat :=
  Nat.add ec85815_4185_1_410 ec85815_4185_1_412

omit hf hc in
theorem ec85815_4185_1_417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_413 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_414 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_413 ec85815_4185_1_414) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_413 ec85815_4185_1_414

omit hf hc in
theorem ec85815_4185_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν)) (Nat.add ec85815_4185_1_413 ec85815_4185_1_414) Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 66856423085444118768572) ec85815_4185_1_164 (Nat.add ec85815_4185_1_413 ec85815_4185_1_414)) Bool.true → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 66856423085444118768572) ec85815_4185_1_164 (ec85815_4185_1_395 P C f m ν) (Nat.add ec85815_4185_1_413 ec85815_4185_1_414)

omit hf hc in
theorem ec85815_4185_1_419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_413 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_414 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_413 ec85815_4185_1_414) (Bool.or Bool.true t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_417 P C f m ν Bool.true

omit hf hc in
theorem ec85815_4185_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_413 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_414 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_413 ec85815_4185_1_414) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_419 P C f m ν Bool.true

omit hf hc in
theorem ec85815_4185_1_425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_80 m ν) ec85815_4185_1_239 → @Eq.{1} Real (ec85815_4185_1_75 m ν) (ec85815_4185_1_80 m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_255 ec85815_4185_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_403 P C f m ν (ec85815_4185_1_75 m ν) (ec85815_4185_1_80 m ν) ec85815_4185_1_255 ec85815_4185_1_239 (ec85815_4185_1_422 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_75 m ν) ec85815_4185_1_254 → @LT.lt.{0} Real Real.instLT (ec85815_4185_1_115 P C) (ec85815_4185_1_75 m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_252 ec85815_4185_1_254) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_404 P C f m ν (ec85815_4185_1_115 P C) (ec85815_4185_1_75 m ν) ec85815_4185_1_252 ec85815_4185_1_254 (ec85815_4185_1_427 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_111 f) ec85815_4185_1_18) ec85815_4185_1_317 → @Eq.{1} Real (ec85815_4185_1_150 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_111 f) ec85815_4185_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_250 ec85815_4185_1_317) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_403 P C f m ν (ec85815_4185_1_150 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_111 f) ec85815_4185_1_18) ec85815_4185_1_250 ec85815_4185_1_317 (ec85815_4185_1_430 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LT.lt.{0} Real Real.instLT (ec85815_4185_1_115 P C) (ec85815_4185_1_75 m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_252 ec85815_4185_1_254) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_429 P C f m ν (ec85815_4185_1_424 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_130 P C f) ec85815_4185_1_209 → @LE.le.{0} Real Real.instLE (ec85815_4185_1_36 ν) (ec85815_4185_1_130 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_243 ec85815_4185_1_209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_401 P C f m ν (ec85815_4185_1_36 ν) (ec85815_4185_1_130 P C f) ec85815_4185_1_243 ec85815_4185_1_209 (ec85815_4185_1_442 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_36 ν) ec85815_4185_1_244 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_39 m) (ec85815_4185_1_36 ν)) (Nat.add ec85815_4185_1_240 ec85815_4185_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_406 P C f m ν (ec85815_4185_1_39 m) (ec85815_4185_1_36 ν) ec85815_4185_1_240 ec85815_4185_1_244 (ec85815_4185_1_448 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_150 f) ec85815_4185_1_249 → @LE.le.{0} Real Real.instLE (ec85815_4185_1_39 m) (ec85815_4185_1_150 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_241 ec85815_4185_1_249) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_401 P C f m ν (ec85815_4185_1_39 m) (ec85815_4185_1_150 f) ec85815_4185_1_241 ec85815_4185_1_249 (ec85815_4185_1_447 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_39 m) (ec85815_4185_1_36 ν)) ec85815_4185_1_316 → @Eq.{1} Real (ec85815_4185_1_80 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_39 m) (ec85815_4185_1_36 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_238 ec85815_4185_1_316) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_403 P C f m ν (ec85815_4185_1_80 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_39 m) (ec85815_4185_1_36 ν)) ec85815_4185_1_238 ec85815_4185_1_316 (ec85815_4185_1_452 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_86 P) ec85815_4185_1_50) ec85815_4185_1_278 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4185_1_100 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_86 P) ec85815_4185_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_233 ec85815_4185_1_278) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_404 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4185_1_100 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_86 P) ec85815_4185_1_50) ec85815_4185_1_233 ec85815_4185_1_278 (ec85815_4185_1_471 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_6 f)) (Nat.mul (nat_lit 5) ec85815_4185_1_226) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_407 P C f m ν (ec85815_4185_1_6 f) ec85815_4185_1_226 (nat_lit 5) (ec85815_4185_1_474 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_75 m ν) (ec85815_4185_1_80 m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_255 ec85815_4185_1_239) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_425 P C f m ν (ec85815_4185_1_453 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_97 f) ec85815_4185_1_225 → @Eq.{1} Real (ec85815_4185_1_97 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4185_1_6 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_229 ec85815_4185_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4185_1_6 f)) (ec85815_4185_1_97 f) ec85815_4185_1_229 ec85815_4185_1_225 (ec85815_4185_1_476 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_4185_1_39 m) (ec85815_4185_1_150 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_241 ec85815_4185_1_249) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_451 P C f m ν (ec85815_4185_1_432 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_18 ec85815_4185_1_259 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_111 f) ec85815_4185_1_18) (Nat.add ec85815_4185_1_223 ec85815_4185_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_406 P C f m ν (ec85815_4185_1_111 f) ec85815_4185_1_18 ec85815_4185_1_223 ec85815_4185_1_259 (ec85815_4185_1_485 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_132 P)) ec85815_4185_1_208 → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_132 P)) (ec85815_4185_1_31 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_219 ec85815_4185_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (ec85815_4185_1_31 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_132 P)) ec85815_4185_1_219 ec85815_4185_1_208 (ec85815_4185_1_494 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_50 ec85815_4185_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_86 P) ec85815_4185_1_50) (Nat.add ec85815_4185_1_218 ec85815_4185_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_406 P C f m ν (ec85815_4185_1_86 P) ec85815_4185_1_50 ec85815_4185_1_218 ec85815_4185_1_173 (ec85815_4185_1_501 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_111 f) ec85815_4185_1_18) (Nat.add ec85815_4185_1_223 ec85815_4185_1_259) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_492 P C f m ν (ec85815_4185_1_399 P C f m ν ec85815_4185_1_163 ec85815_4185_1_18 (ec85815_4185_1_394 P C f m ν) (ec85815_4185_1_400 P C f m ν))

omit hf hc in
theorem ec85815_4185_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_52 P C) ec85815_4185_1_213 → @LE.le.{0} Real Real.instLE (ec85815_4185_1_104 P) (ec85815_4185_1_52 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_216 ec85815_4185_1_213) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_401 P C f m ν (ec85815_4185_1_104 P) (ec85815_4185_1_52 P C) ec85815_4185_1_216 ec85815_4185_1_213 (ec85815_4185_1_507 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_39 m) (ec85815_4185_1_36 ν)) (Nat.add ec85815_4185_1_240 ec85815_4185_1_244) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_450 P C f m ν (ec85815_4185_1_443 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_52 P C) ec85815_4185_1_213 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_90 f) (ec85815_4185_1_52 P C)) (Nat.add ec85815_4185_1_210 ec85815_4185_1_213) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_406 P C f m ν (ec85815_4185_1_90 f) (ec85815_4185_1_52 P C) ec85815_4185_1_210 ec85815_4185_1_213 (ec85815_4185_1_517 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_6 f)) ec85815_4185_1_231 → @Eq.{1} Real (ec85815_4185_1_90 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_6 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_211 ec85815_4185_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_403 P C f m ν (ec85815_4185_1_90 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_6 f)) ec85815_4185_1_211 ec85815_4185_1_231 (ec85815_4185_1_519 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_90 f) (ec85815_4185_1_52 P C)) ec85815_4185_1_287 → @Eq.{1} Real (ec85815_4185_1_130 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_90 f) (ec85815_4185_1_52 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_207 ec85815_4185_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_403 P C f m ν (ec85815_4185_1_130 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_90 f) (ec85815_4185_1_52 P C)) ec85815_4185_1_207 ec85815_4185_1_287 (ec85815_4185_1_523 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_132 P)) (Nat.mul (nat_lit 5) ec85815_4185_1_206) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_407 P C f m ν (ec85815_4185_1_132 P) ec85815_4185_1_206 (nat_lit 5) (ec85815_4185_1_528 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_150 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_111 f) ec85815_4185_1_18) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_250 ec85815_4185_1_317) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_433 P C f m ν (ec85815_4185_1_509 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_250 ec85815_4185_1_317) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_555 P C f m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_4185_1_143 f) (ec85815_4185_1_101 f) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4185_1_84 (ec85815_4185_1_101 f) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))) (@Eq.refl.{1} Bool Bool.true)).1 ((ec85815_4185_1_94 f).2.1 ((ec85815_4185_1_63 f).1 (ec85815_4185_1_258 P f hf))))

omit hf hc in
theorem ec85815_4185_1_558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec85815_4185_1_190 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4185_1_190 (ec85815_4185_1_554 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_95 P) ec85815_4185_1_50) ec85815_4185_1_265 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4185_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_95 P) ec85815_4185_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_197 ec85815_4185_1_265) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_404 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4185_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_95 P) ec85815_4185_1_50) ec85815_4185_1_197 ec85815_4185_1_265 (ec85815_4185_1_551 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_345) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_345 Bool.false (nat_lit 12799) (ec85815_4185_1_557 P C f m ν hf)

omit hf hc in
theorem ec85815_4185_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_31 P) ec85815_4185_1_221 → @Eq.{1} Real (ec85815_4185_1_31 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_190 ec85815_4185_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_4185_1_31 P) ec85815_4185_1_190 ec85815_4185_1_221 (ec85815_4185_1_558 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_50 ec85815_4185_1_173 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_95 P) ec85815_4185_1_50) (Nat.add ec85815_4185_1_188 ec85815_4185_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_406 P C f m ν (ec85815_4185_1_95 P) ec85815_4185_1_50 ec85815_4185_1_188 ec85815_4185_1_173 (ec85815_4185_1_561 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (ec85815_4185_1_120 P) ec85815_4185_1_202 → @Eq.{1} Real (ec85815_4185_1_120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_193 ec85815_4185_1_202) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_402 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec85815_4185_1_120 P) ec85815_4185_1_193 ec85815_4185_1_202 (ec85815_4185_1_559 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_4185_1_38) (Nat.mul (nat_lit 1048576) ec85815_4185_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_407 P C f m ν ec85815_4185_1_38 ec85815_4185_1_167 (nat_lit 1048576) (ec85815_4185_1_591 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_4185_1_36 ν) (ec85815_4185_1_130 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_243 ec85815_4185_1_209) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_446 P C f m ν (ec85815_4185_1_525 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_97 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4185_1_6 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_229 ec85815_4185_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_483 P C f m ν (ec85815_4185_1_478 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_229 ec85815_4185_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_605 P C f m ν (ec85815_4185_1_63 f).2.1

omit hf hc in
theorem ec85815_4185_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_80 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_39 m) (ec85815_4185_1_36 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_238 ec85815_4185_1_316) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_457 P C f m ν (ec85815_4185_1_515 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_308 Bool.false (nat_lit 12799) (ec85815_4185_1_606 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_327 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_309 ec85815_4185_1_327) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_309 ec85815_4185_1_327 Bool.false Bool.false (ec85815_4185_1_608 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_305 ec85815_4185_1_300) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_305 ec85815_4185_1_300 Bool.false Bool.false (ec85815_4185_1_616 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_343 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_301 ec85815_4185_1_343) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_301 ec85815_4185_1_343 Bool.false Bool.false (ec85815_4185_1_617 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_90 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_6 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_211 ec85815_4185_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_522 P C f m ν (ec85815_4185_1_477 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_211 ec85815_4185_1_231) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_622 P C f m ν (ec85815_4185_1_64 f).2.1

omit hf hc in
theorem ec85815_4185_1_624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_298) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_298 Bool.false (nat_lit 12799) (ec85815_4185_1_623 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_295 ec85815_4185_1_349) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_295 ec85815_4185_1_349 Bool.false Bool.false (ec85815_4185_1_631 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LE.le.{0} Real Real.instLE (ec85815_4185_1_104 P) (ec85815_4185_1_52 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_216 ec85815_4185_1_213) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_511 P C f m ν (ec85815_4185_1_514 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_216 ec85815_4185_1_213) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_636 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4185_1_96 P) (ec85815_4185_1_37 P C) (ec85815_4185_1_8 P C) (ec85815_4185_1_98 P))

omit hf hc in
theorem ec85815_4185_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_296 ec85815_4185_1_292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_296 ec85815_4185_1_292 Bool.false Bool.false (ec85815_4185_1_633 P C f m ν hf)

omit hf hc in
theorem ec85815_4185_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_289) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_289 Bool.false (nat_lit 12799) (ec85815_4185_1_637 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4185_1_132 P)) (ec85815_4185_1_31 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_219 ec85815_4185_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_499 P C f m ν (ec85815_4185_1_530 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_219 ec85815_4185_1_208) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_640 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4185_1_132 P) (ec85815_4185_1_31 P) Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec85815_4185_1_31 P) ec85815_4185_1_106 Bool.false (nat_lit 1) (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec85815_4185_1_87 Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 5)))))

omit hf hc in
theorem ec85815_4185_1_642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_90 f) (ec85815_4185_1_52 P C)) (Nat.add ec85815_4185_1_210 ec85815_4185_1_213) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_521 P C f m ν (ec85815_4185_1_514 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_288) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_288 Bool.false (nat_lit 12799) (ec85815_4185_1_641 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_31 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_190 ec85815_4185_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_568 P C f m ν (ec85815_4185_1_496 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_190 ec85815_4185_1_221) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_644 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

omit hf hc in
theorem ec85815_4185_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_284) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_284 Bool.false (nat_lit 12799) (ec85815_4185_1_645 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_309 ec85815_4185_1_327) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_615 P C f m ν (ec85815_4185_1_461 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_355 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_286 ec85815_4185_1_355) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_286 ec85815_4185_1_355 Bool.false Bool.false (ec85815_4185_1_646 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_86 P) ec85815_4185_1_50) (Nat.add ec85815_4185_1_218 ec85815_4185_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_504 P C f m ν (ec85815_4185_1_596 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_120 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_193 ec85815_4185_1_202) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_571 P C f m ν (ec85815_4185_1_538 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_193 ec85815_4185_1_202) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_657 P C f m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4185_1_120 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4185_1_88 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

omit hf hc in
theorem ec85815_4185_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 1677721599)) ec85815_4185_1_276) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_276 Bool.false (nat_lit 1677721599) (ec85815_4185_1_658 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_279 ec85815_4185_1_293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_279 ec85815_4185_1_293 Bool.false Bool.false (ec85815_4185_1_659 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4185_1_397 P C f m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_95 P) ec85815_4185_1_50) (Nat.add ec85815_4185_1_188 ec85815_4185_1_173) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_569 P C f m ν (ec85815_4185_1_596 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @Eq.{1} Real (ec85815_4185_1_130 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_90 f) (ec85815_4185_1_52 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_207 ec85815_4185_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_526 P C f m ν (ec85815_4185_1_642 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_207 ec85815_4185_1_287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_692 P C f m ν ((ec85815_4185_1_116 P C f).2.2.2.2.2.2.2.2.2.2.1 ((ec85815_4185_1_116 P C f).1 ((ec85815_4185_1_64 f).1 (ec85815_4185_1_258 P f hf)) (ec85815_4185_1_152 P C)))

omit hf hc in
theorem ec85815_4185_1_695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_336 Bool.false (nat_lit 12799) (ec85815_4185_1_693 P C f m ν hf)

omit hf hc in
theorem ec85815_4185_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4185_1_100 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_86 P) ec85815_4185_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_233 ec85815_4185_1_278) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_475 P C f m ν (ec85815_4185_1_655 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_346 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_338 ec85815_4185_1_346) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_338 ec85815_4185_1_346 Bool.false Bool.false (ec85815_4185_1_695 P C f m ν hf)

omit hf hc in
theorem ec85815_4185_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_233 ec85815_4185_1_278) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_698 P C f m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_4185_1_86 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) ec85815_4185_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)

omit hf hc in
theorem ec85815_4185_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4185_1_334) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_334 Bool.true (nat_lit 12799) (ec85815_4185_1_700 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_305 ec85815_4185_1_300) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_619 P C f m ν (ec85815_4185_1_624 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_364 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_350 ec85815_4185_1_364) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_350 ec85815_4185_1_364 Bool.false Bool.false (ec85815_4185_1_705 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_296 ec85815_4185_1_292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_638 P C f m ν hf (ec85815_4185_1_639 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4185_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4185_1_95 P) ec85815_4185_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_197 ec85815_4185_1_265) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_563 P C f m ν (ec85815_4185_1_672 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_197 ec85815_4185_1_265) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_708 P C f m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_4185_1_95 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_4185_1_5 P) ec85815_4185_1_33 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1)

omit hf hc in
theorem ec85815_4185_1_710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.mul (Nat.succ (nat_lit 16777215987199)) ec85815_4185_1_314) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_408 P C f m ν ec85815_4185_1_314 Bool.true (nat_lit 16777215987199) (ec85815_4185_1_709 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_337 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_315 ec85815_4185_1_337) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_315 ec85815_4185_1_337 Bool.true Bool.true (ec85815_4185_1_710 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_338 ec85815_4185_1_346) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_699 P C f m ν hf (ec85815_4185_1_564 P C f m ν hf)

omit hf hc in
theorem ec85815_4185_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_286 ec85815_4185_1_355) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_651 P C f m ν (ec85815_4185_1_649 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_279 ec85815_4185_1_293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_663 P C f m ν (ec85815_4185_1_643 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_351 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_347 ec85815_4185_1_351) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_347 ec85815_4185_1_351 Bool.false Bool.false (ec85815_4185_1_716 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_295 ec85815_4185_1_349) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_634 P C f m ν (ec85815_4185_1_707 P C f m ν hf)

omit hf hc in
theorem ec85815_4185_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_315 ec85815_4185_1_337) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_711 P C f m ν (ec85815_4185_1_702 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_362 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_358 ec85815_4185_1_362) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_358 ec85815_4185_1_362 Bool.true Bool.false (ec85815_4185_1_725 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_352 ec85815_4185_1_367) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_701 P C f m ν (ec85815_4185_1_713 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_347 ec85815_4185_1_351) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_717 P C f m ν (ec85815_4185_1_703 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_383 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_371 ec85815_4185_1_383) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_371 ec85815_4185_1_383 Bool.false Bool.false (ec85815_4185_1_728 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_350 ec85815_4185_1_364) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_706 P C f m ν (ec85815_4185_1_722 P C f m ν hf)

omit hf hc in
theorem ec85815_4185_1_735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_378 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_374 ec85815_4185_1_378) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_374 ec85815_4185_1_378 Bool.false Bool.false (ec85815_4185_1_734 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_371 ec85815_4185_1_383) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) ↦ ec85815_4185_1_729 P C f m ν (ec85815_4185_1_727 P C f m ν)

omit hf hc in
theorem ec85815_4185_1_739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_374 ec85815_4185_1_378) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_735 P C f m ν (ec85815_4185_1_731 P C f m ν hf)

omit hf hc in
theorem ec85815_4185_1_740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) ec85815_4185_1_412 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4185_1_397 P C f m ν) (Nat.add ec85815_4185_1_410 ec85815_4185_1_412) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4185_1_409 P C f m ν ec85815_4185_1_410 ec85815_4185_1_412 Bool.false Bool.true (ec85815_4185_1_739 P C f m ν hf)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From encoded lists to padded lists

At the initial scale match each block of the padding list to its right
translate by the corresponding small mask. Correct the translated list
modulo `ℓ^s` to obtain its encoding. At the final scale, centrality of the
translation allows us to use the same matching permutation at every label.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom_central)
open OAI.NumberTheory.ABC Decoder Transport Real

variable {P : ProbeParameters} {C : Setup P} {L : ℝ}
    (b : Pad C L)

attribute [local instance] s_ne_zero

variable (y : Label P → ℤ)

variable (hy : Admissible P y)
include hy

omit hy in
theorem ec27420_2864_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P) ec27420_2864_1_122 (ec27420_2864_1_629 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P)

omit hy in
theorem ec27420_2864_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_2864_1_122 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 10725960) ec27420_2864_1_122 (ec27420_2864_1_629 P)

omit hy in
theorem ec27420_2864_1_657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_652 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_2864_1_652 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec27420_2864_1_652 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


