-- Prove2me | Definitions.hex_ec.hex_17.Def_OAIQ844VE484
-- name    : OAIQ844VE484
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:08:09.446731+00:00
-- url     : https://prove2.me/theorems/ec17fba0-ad7d-57fd-b55c-62e73afae5dd
-- title:
--   Definitions bundle OAIQ844VE484 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 205 declarations of OpenAI's Lean: 205 definitions. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_2864_1_721`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1008`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1013`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1016`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1020`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1040`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1045`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1048`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1064`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1075`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1084`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1092`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1093`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1094`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1096`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1176`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1197`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1222` and 165 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE479` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE486`, `OAIQ844VE487`, `OAIQ844VE488` and `OAIQ844VE489`.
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
import Definitions.hex_7a.hex_eb.Def_OAIQ844VE479

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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
@[reducible] noncomputable def ec85815_4452_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec85815_4452_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec85815_4452_1_77

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_84

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec85815_4452_1_170

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_130

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_136

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_237 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_255 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_4452_1_132

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_174

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_267

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_224

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_216

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_237

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_323 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_255

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131138340667974379114800))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_331 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_14 (ec85815_4452_1_171 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_322

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_345 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_4452_1_150 (ec85815_4452_1_119 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_355 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_293

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_323

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_317

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_364 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_291

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_377 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (D : Real) ↦ ec85815_4452_1_345 P C D

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_379 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_357

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_382 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_361

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_384 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_332 (ec85815_4452_1_26 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_364

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_355

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_396 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_341

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_401 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_388

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_402 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_379

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_387

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_382

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_396

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_418 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_411

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_401

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_427 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_4452_1_345 P C ec85815_4452_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_402

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_409

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_404

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec85815_4452_1_36) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec85815_4452_1_36 ec85815_4452_1_111 ec85815_4452_1_231

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_4452_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec85815_4452_1_18 ec85815_4452_1_111 ec85815_4452_1_226

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_443 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_384 P ec85815_4452_1_88

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_445 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec85815_4452_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec85815_4452_1_16 ec85815_4452_1_61 ec85815_4452_1_324

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_447 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_4452_1_39) :=
  ec85815_4452_1_91 ec85815_4452_1_52 ec85815_4452_1_320

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_448 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (D : Real) ↦ ec85815_4452_1_150 (ec85815_4452_1_377 P C D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_434

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_451 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_423

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_430

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_456 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_418

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_428

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_462 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_443 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_467 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_449

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_469 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_4452_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_91 ec85815_4452_1_111 (ec85815_4452_1_331 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_471 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_451

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_477 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_452

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_480 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_4452_1_39) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_91 (ec85815_4452_1_171 P) ec85815_4452_1_320

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_487 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec85815_4452_1_462 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4452_1_17) :=
  ec85815_4452_1_73 ec85815_4452_1_415

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_491 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec85815_4452_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec85815_4452_1_28 ec85815_4452_1_204 ec85815_4452_1_312

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_492 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (ec85815_4452_1_443 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_496 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_471

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_502 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_467

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_516 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (f : Real) ↦ ec85815_4452_1_1 (ec85815_4452_1_454 f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_519 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_502

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_496

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_535 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (D : Real) ↦ ec85815_4452_1_345 P C (ec85815_4452_1_375 D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_539 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_150 ec85815_4452_1_433 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_542 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_150 ec85815_4452_1_420 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_545 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_4452_1_542 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_554 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_519

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_527

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_572 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_545 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_577 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec85815_4452_1_63) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec85815_4452_1_63 ec85815_4452_1_61 ec85815_4452_1_439

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_4452_1_87) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec85815_4452_1_87 ec85815_4452_1_52 ec85815_4452_1_441

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_580 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_150 (ec85815_4452_1_413 f) (ec85815_4452_1_119 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_598 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) ec85815_4452_1_4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) ec85815_4452_1_4 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_492 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_600 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_580 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_606 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_242 (ec85815_4452_1_9 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_608 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4452_1_17) :=
  fun (m : Nat) ↦ ec85815_4452_1_488 (ec85815_4452_1_227 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_619 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_4452_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_4452_1_65) :=
  ec85815_4452_1_147 ec85815_4452_1_522

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_620 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ Real.exp (ec85815_4452_1_606 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_621 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_345 P C (ec85815_4452_1_453 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_627 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_19 ec85815_4452_1_415 ec85815_4452_1_326

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_636 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_4452_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_147 (ec85815_4452_1_93 P) (ec85815_4452_1_480 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_638 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4452_1_17) :=
  ec85815_4452_1_488 ec85815_4452_1_290

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_639 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec85815_4452_1_621 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_647 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec85815_4452_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4452_1_85) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec85815_4452_1_85 (ec85815_4452_1_569 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_649 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec85815_4452_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec85815_4452_1_32 ec85815_4452_1_455 ec85815_4452_1_288

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_24 ec85815_4452_1_455 ec85815_4452_1_305

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_654 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec85815_4452_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec85815_4452_1_45 ec85815_4452_1_455 ec85815_4452_1_284

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_659 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec85815_4452_1_47) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec85815_4452_1_47 (ec85815_4452_1_462 P) ec85815_4452_1_289

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_667 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec85815_4452_1_86 (ec85815_4452_1_598 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_674 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_13 (ec85815_4452_1_621 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_681 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_682 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec85815_4452_1_7) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec85815_4452_1_7 (ec85815_4452_1_539 P) (ec85815_4452_1_164 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_687 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec85815_4452_1_27) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec85815_4452_1_27 (ec85815_4452_1_542 P) (ec85815_4452_1_156 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_702 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec85815_4452_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec85815_4452_1_23 ec85815_4452_1_507 ec85815_4452_1_321

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_704 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec85815_4452_1_169 ec85815_4452_1_638

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_708 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_448 P C D (ec85815_4452_1_453 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_714 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_29) :=
  fun (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_29 (ec85815_4452_1_530 D) ec85815_4452_1_286

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_716 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_2) :=
  fun (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) ec85815_4452_1_2 (ec85815_4452_1_530 D) ec85815_4452_1_299

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_719 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_3) :=
  fun (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) ec85815_4452_1_3 (ec85815_4452_1_530 D) ec85815_4452_1_297

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_722 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec85815_4452_1_708 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_726 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_263 (ec85815_4452_1_636 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_729 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_731 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec85815_4452_1_132) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec85815_4452_1_132 ec85815_4452_1_51 ec85815_4452_1_579

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_732 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_4452_1_37) :=
  fun (m : Nat) ↦ ec85815_4452_1_72 (ec85815_4452_1_567 m) (ec85815_4452_1_213 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_758 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_761 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec85815_4452_1_83) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec85815_4452_1_83 ec85815_4452_1_51 ec85815_4452_1_649

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_769 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec85815_4452_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec85815_4452_1_67 ec85815_4452_1_455 ec85815_4452_1_445

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_773 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_4452_1_78 ec85815_4452_1_702

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_783 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4531024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4531024) ec85815_4452_1_81) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4531024) ec85815_4452_1_81 (ec85815_4452_1_93 P) (ec85815_4452_1_659 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_784 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_42 (ec85815_4452_1_734 m t) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_788 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec85815_4452_1_161 (ec85815_4452_1_732 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_793 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec85815_4452_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec85815_4452_1_77 ec85815_4452_1_455 ec85815_4452_1_491

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_801 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_4452_1_65) :=
  ec85815_4452_1_619 ec85815_4452_1_447

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_811 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_820 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_831 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec85815_4452_1_65) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_619 (ec85815_4452_1_469 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_835 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_853 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_854 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_150 (ec85815_4452_1_745 f) (ec85815_4452_1_119 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_860 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_150 (ec85815_4452_1_580 P C f) ec85815_4452_1_458

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_873 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_854 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_879 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4452_1_17) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_73 (ec85815_4452_1_207 t) (ec85815_4452_1_784 m t)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_881 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec85815_4452_1_263 ec85815_4452_1_801

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_884 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_82) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_82 ec85815_4452_1_455 ec85815_4452_1_627

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_895 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_42 (ec85815_4452_1_860 P C f) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_898 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_263 (ec85815_4452_1_831 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_907 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_150 (ec85815_4452_1_854 P C f) D

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_917 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_907 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_920 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4452_1_85) :=
  fun (m : Nat) ↦ ec85815_4452_1_647 m (ec85815_4452_1_608 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_922 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_64) :=
  fun (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) ec85815_4452_1_64 ec85815_4452_1_455 (ec85815_4452_1_716 D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_927 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_90) :=
  fun (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_90 ec85815_4452_1_455 (ec85815_4452_1_714 D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_930 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_13 (ec85815_4452_1_907 P C f D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_935 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_345 P C (ec85815_4452_1_863 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_953 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec85815_4452_1_37) :=
  fun (f : Real) ↦ ec85815_4452_1_72 (ec85815_4452_1_759 f) (ec85815_4452_1_516 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_963 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec85815_4452_1_230 (ec85815_4452_1_920 m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_973 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → Real :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_345 P C (ec85815_4452_1_909 f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_977 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10725960) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10725960) ec85815_4452_1_170) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10725960) ec85815_4452_1_170 (ec85815_4452_1_462 P) ec85815_4452_1_793

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_990 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (f : Real) ↦ ec85815_4452_1_161 (ec85815_4452_1_953 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1008 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_136) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_136 (ec85815_4452_1_443 P) ec85815_4452_1_884

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1013 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_84) :=
  fun (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_84 (ec85815_4452_1_781 f) ec85815_4452_1_651

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1016 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1020 :
    Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_74) :=
  fun (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) ec85815_4452_1_74 (ec85815_4452_1_734 m t) (ec85815_4452_1_719 D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1037 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4452_1_85) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_647 m (ec85815_4452_1_879 m t)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1040 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec85815_4452_1_17) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_73 (ec85815_4452_1_580 P C f) (ec85815_4452_1_895 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1045 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec85815_4452_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_75 (ec85815_4452_1_854 P C f) (ec85815_4452_1_674 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1048 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_224) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_224 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1008 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1062 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_169 (ec85815_4452_1_1040 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1064 :
    Nat → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_230 (ec85815_4452_1_1037 m t)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1075 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4452_1_126 (ec85815_4452_1_1045 P C f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1084 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec85815_4452_1_43) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_75 (ec85815_4452_1_708 P C f D) (ec85815_4452_1_930 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1092 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_126 (ec85815_4452_1_1084 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1093 :
    Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_160) :=
  fun (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) ec85815_4452_1_160 (ec85815_4452_1_763 m t) (ec85815_4452_1_922 D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1094 :
    Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_130) :=
  fun (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_130 (ec85815_4452_1_763 m t) (ec85815_4452_1_927 D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1096 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_174) :=
  fun (f D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_174 (ec85815_4452_1_548 D) (ec85815_4452_1_1013 f)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1112 :
    Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_216) :=
  fun (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_216 (ec85815_4452_1_97 m) (ec85815_4452_1_1094 m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1113 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_267) :=
  fun (f D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_267 ec85815_4452_1_60 (ec85815_4452_1_1096 f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1118 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_293) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_293 (ec85815_4452_1_594 m) (ec85815_4452_1_1048 P)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1120 :
    Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_158) :=
  fun (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) ec85815_4452_1_158 (ec85815_4452_1_763 m t) (ec85815_4452_1_1020 m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1127 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_255) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) ec85815_4452_1_255 (ec85815_4452_1_443 P) (ec85815_4452_1_1093 m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1151 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) ec85815_4452_1_323 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1127 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1156 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_317) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_317 (ec85815_4452_1_443 P) (ec85815_4452_1_1112 m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1163 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_237) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) ec85815_4452_1_237 (ec85815_4452_1_443 P) (ec85815_4452_1_1120 m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1171 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_291 (ec85815_4452_1_600 P C f) (ec85815_4452_1_1113 f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1172 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_355) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_355 (ec85815_4452_1_539 P) (ec85815_4452_1_1118 P m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1173 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_361) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_361 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1156 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1175 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_322) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) ec85815_4452_1_322 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1163 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1176 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_357) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) ec85815_4452_1_357 (ec85815_4452_1_277 t) (ec85815_4452_1_1151 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1182 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_388) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_388 D (ec85815_4452_1_1172 P m)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1197 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_364) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_364 (ec85815_4452_1_442 f) (ec85815_4452_1_1171 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1201 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_401) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_401 (ec85815_4452_1_207 t) (ec85815_4452_1_1182 P m D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1202 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_382) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_382 (ec85815_4452_1_539 P) (ec85815_4452_1_1173 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1204 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_341) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) ec85815_4452_1_341 (ec85815_4452_1_539 P) (ec85815_4452_1_1175 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1206 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_379) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) ec85815_4452_1_379 (ec85815_4452_1_539 P) (ec85815_4452_1_1176 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1216 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_387 (ec85815_4452_1_189 P C) (ec85815_4452_1_1197 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1218 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_396) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) ec85815_4452_1_396 D (ec85815_4452_1_1204 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1219 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_409) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_409 D (ec85815_4452_1_1202 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1222 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_423) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_423 (ec85815_4452_1_57 m) (ec85815_4452_1_1201 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1223 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_402) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) ec85815_4452_1_402 (ec85815_4452_1_55 D) (ec85815_4452_1_1206 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1229 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_411) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) ec85815_4452_1_411 (ec85815_4452_1_207 t) (ec85815_4452_1_1218 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1231 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) ec85815_4452_1_428) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) ec85815_4452_1_428 D (ec85815_4452_1_1223 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1240 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_430) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_430 (ec85815_4452_1_572 P) (ec85815_4452_1_1219 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1241 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1253 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_451) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_451 (ec85815_4452_1_530 D) (ec85815_4452_1_1222 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1263 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) ec85815_4452_1_418) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) ec85815_4452_1_418 (ec85815_4452_1_569 m) (ec85815_4452_1_1229 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1265 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_404) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_404 (ec85815_4452_1_917 P C f D) (ec85815_4452_1_1216 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1273 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1281 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) ec85815_4452_1_452) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) ec85815_4452_1_452 (ec85815_4452_1_542 P) (ec85815_4452_1_1240 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1284 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_471) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_471 (ec85815_4452_1_734 m t) (ec85815_4452_1_1253 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1289 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1303 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_434) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_434 (ec85815_4452_1_873 P C f) (ec85815_4452_1_1265 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1305 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_449) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_449 (ec85815_4452_1_44 D) (ec85815_4452_1_1303 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1307 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_496) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_496 (ec85815_4452_1_763 m t) (ec85815_4452_1_1284 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1312 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667974379114800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667974379114800) ec85815_4452_1_527) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667974379114800) ec85815_4452_1_527 (ec85815_4452_1_569 m) (ec85815_4452_1_1307 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1317 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1335 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_467) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_467 (ec85815_4452_1_1028 m ν t) (ec85815_4452_1_1305 P C f D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1339 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_502) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_502 (ec85815_4452_1_709 m ν) (ec85815_4452_1_1335 P C f m ν t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1341 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_519) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_519 (ec85815_4452_1_778 m t) (ec85815_4452_1_1339 P C f m ν t D)

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1344 :
    (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) → OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P → Real → Nat → Nat → Int → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2213444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2213444) ec85815_4452_1_554) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2213444) ec85815_4452_1_554 (ec85815_4452_1_482 f) (ec85815_4452_1_1341 P C f m ν t D)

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
@[reducible] noncomputable def ec27420_2864_1_721 :
    OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790517935282666600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790517935282666600) ec27420_2864_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790517935282666600) ec27420_2864_1_209 (ec27420_2864_1_268 P) (ec27420_2864_1_705 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


