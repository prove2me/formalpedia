-- Prove2me | Definitions.hex_98.hex_85.Def_OAIQ844VE493
-- name    : OAIQ844VE493
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:41:27.007066+00:00
-- url     : https://prove2.me/theorems/98853185-93b6-5b0e-8983-cdbb0575459f
-- title:
--   Definitions bundle OAIQ844VE493 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 86 declarations of OpenAI's Lean: 19 definitions and 67 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_187`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE486`, `OAIQ844VE487`, `OAIQ844VE488` and `OAIQ844VE489` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE496`, `OAIQ844VE497`, `OAIQ844VE498`, `OAIQ844VE499`, `OAIQ844VE500` and `OAIQ844VE501`.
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
import Definitions.hex_64.hex_30.Def_OAIQ844VE486
import Definitions.hex_75.hex_13.Def_OAIQ844VE487
import Definitions.hex_45.hex_65.Def_OAIQ844VE488
import Definitions.hex_55.hex_b4.Def_OAIQ844VE489

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_4452_1_1336 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (ec85815_4452_1_569 m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_569 m) y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1323 P m t D (ec85815_4452_1_569 m)

omit hf hc in
theorem ec85815_4452_1_1350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_428 (ec85815_4452_1_1223 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1244 P m t D ec85815_4452_1_428 D (ec85815_4452_1_1223 P m t D) (ec85815_4452_1_1242 P m t D)

omit hf hc in
theorem ec85815_4452_1_1351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)) D (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_457 ec85815_4452_1_428) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1243 P m t D ec85815_4452_1_428 D (ec85815_4452_1_1223 P m t D) (ec85815_4452_1_1242 P m t D)

omit hf hc in
theorem ec85815_4452_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_402 (ec85815_4452_1_1206 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1244 P m t D ec85815_4452_1_402 (ec85815_4452_1_55 D) (ec85815_4452_1_1206 P m t D) (ec85815_4452_1_1350 P m t D)

omit hf hc in
theorem ec85815_4452_1_1387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (ec85815_4452_1_569 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_556 ec85815_4452_1_527) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1321 P m t D ec85815_4452_1_527 (ec85815_4452_1_569 m) (ec85815_4452_1_1307 P m t D) (ec85815_4452_1_1319 P m t D)

omit hf hc in
theorem ec85815_4452_1_1392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_379 (ec85815_4452_1_1176 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1244 P m t D ec85815_4452_1_379 (ec85815_4452_1_539 P) (ec85815_4452_1_1176 P m t D) (ec85815_4452_1_1369 P m t D)

omit hf hc in
theorem ec85815_4452_1_1397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_357 (ec85815_4452_1_1151 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1244 P m t D ec85815_4452_1_357 (ec85815_4452_1_277 t) (ec85815_4452_1_1151 P m t D) (ec85815_4452_1_1392 P m t D)

omit hf hc in
theorem ec85815_4452_1_1400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_323 (ec85815_4452_1_1127 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1244 P m t D ec85815_4452_1_323 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1127 P m t D) (ec85815_4452_1_1397 P m t D)

omit hf hc in
theorem ec85815_4452_1_1404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_255 (ec85815_4452_1_1093 m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1244 P m t D ec85815_4452_1_255 (ec85815_4452_1_443 P) (ec85815_4452_1_1093 m t D) (ec85815_4452_1_1400 P m t D)

omit hf hc in
theorem ec85815_4452_1_1410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_160 (ec85815_4452_1_922 D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1244 P m t D ec85815_4452_1_160 (ec85815_4452_1_763 m t) (ec85815_4452_1_922 D) (ec85815_4452_1_1404 P m t D)

omit hf hc in
theorem ec85815_4452_1_1413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_64 (ec85815_4452_1_716 D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1244 P m t D ec85815_4452_1_64 ec85815_4452_1_455 (ec85815_4452_1_716 D) (ec85815_4452_1_1410 P m t D)

omit hf hc in
theorem ec85815_4452_1_1420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) ec85815_4452_1_2 ec85815_4452_1_299 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1244 P m t D ec85815_4452_1_2 (ec85815_4452_1_530 D) ec85815_4452_1_299 (ec85815_4452_1_1413 P m t D)

omit hf hc in
theorem ec85815_4452_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)) ec85815_4452_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_457 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1243 P m t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 368934881474191032361800)) (ec85815_4452_1_1420 P m t D)

omit hf hc in
theorem ec85815_4452_1_1441 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_811 (Nat.add ec85815_4452_1_657 ec85815_4452_1_976) (Bool.or Bool.true Bool.true) :=
  ec85815_4452_1_815 ec85815_4452_1_657 ec85815_4452_1_976 Bool.true Bool.true (ec85815_4452_1_818 ec85815_4452_1_635 Bool.true (nat_lit 38399) (ec85815_4452_1_814 ec85815_4452_1_197 ec85815_4452_1_104 ec85815_4452_1_395 ec85815_4452_1_416 (ec85815_4452_1_943 (nat_lit 69) ec85815_4452_1_1239) (ec85815_4452_1_813 ec85815_4452_1_51 ec85815_4452_1_407 (nat_lit 100) (ec85815_4452_1_808 ec85815_4452_1_132 ec85815_4452_1_51 ec85815_4452_1_579 ec85815_4452_1_810)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec85815_4452_1_162 ec85815_4452_1_765 (Nat.add ec85815_4452_1_497 ec85815_4452_1_538) ec85815_4452_1_197 ec85815_4452_1_104 (Nat.mul (nat_lit 69) ec85815_4452_1_218) (Nat.mul (nat_lit 100) ec85815_4452_1_350) (ec85815_4452_1_839 ec85815_4452_1_111 ec85815_4452_1_218 (nat_lit 69) (ec85815_4452_1_834 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec85815_4452_1_1215)) (ec85815_4452_1_842 ec85815_4452_1_51 ec85815_4452_1_350 (nat_lit 100) (ec85815_4452_1_824 ec85815_4452_1_83 ec85815_4452_1_51 ec85815_4452_1_649 ec85815_4452_1_833)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4452_1_820 ec85815_4452_1_497 ec85815_4452_1_538 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4452_1_820 ec85815_4452_1_197 ec85815_4452_1_474 ec85815_4452_1_309 ec85815_4452_1_344 (ec85815_4452_1_842 ec85815_4452_1_111 ec85815_4452_1_238 (nat_lit 69) (ec85815_4452_1_824 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec85815_4452_1_1215)) (ec85815_4452_1_839 ec85815_4452_1_455 ec85815_4452_1_294 (nat_lit 100) (ec85815_4452_1_834 ec85815_4452_1_32 ec85815_4452_1_455 ec85815_4452_1_288 ec85815_4452_1_1132)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4452_1_820 ec85815_4452_1_508 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_4452_1_820 ec85815_4452_1_455 ec85815_4452_1_51 ec85815_4452_1_306 ec85815_4452_1_351 (ec85815_4452_1_824 ec85815_4452_1_32 ec85815_4452_1_455 ec85815_4452_1_288 ec85815_4452_1_1132) (ec85815_4452_1_834 ec85815_4452_1_83 ec85815_4452_1_51 ec85815_4452_1_649 ec85815_4452_1_833) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec85815_4452_1_815 ec85815_4452_1_596 ec85815_4452_1_782 Bool.true Bool.false (ec85815_4452_1_818 ec85815_4452_1_561 Bool.true (nat_lit 99) (ec85815_4452_1_814 ec85815_4452_1_191 ec85815_4452_1_100 ec85815_4452_1_381 ec85815_4452_1_366 (ec85815_4452_1_943 (nat_lit 61479) ec85815_4452_1_1239) (ec85815_4452_1_813 ec85815_4452_1_50 ec85815_4452_1_327 (nat_lit 6400) (ec85815_4452_1_808 (nat_lit 1) ec85815_4452_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec85815_4452_1_1238)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec85815_4452_1_148 ec85815_4452_1_577 (Nat.add ec85815_4452_1_592 ec85815_4452_1_540) ec85815_4452_1_191 ec85815_4452_1_100 (Nat.mul (nat_lit 61479) ec85815_4452_1_318) (Nat.mul (nat_lit 6400) ec85815_4452_1_222) (ec85815_4452_1_701 ec85815_4452_1_111 ec85815_4452_1_318 (nat_lit 61479) (ec85815_4452_1_680 ec85815_4452_1_36 ec85815_4452_1_111 ec85815_4452_1_231 ec85815_4452_1_1069)) (ec85815_4452_1_695 ec85815_4452_1_50 ec85815_4452_1_222 (nat_lit 6400) (ec85815_4452_1_679 (nat_lit 1) ec85815_4452_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec85815_4452_1_1145)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4452_1_681 ec85815_4452_1_592 ec85815_4452_1_540 Bool.true Bool.false (ec85815_4452_1_693 ec85815_4452_1_559 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4452_1_681 ec85815_4452_1_190 ec85815_4452_1_122 ec85815_4452_1_353 ec85815_4452_1_399 (ec85815_4452_1_695 ec85815_4452_1_111 ec85815_4452_1_285 (nat_lit 20493) (ec85815_4452_1_679 ec85815_4452_1_36 ec85815_4452_1_111 ec85815_4452_1_231 ec85815_4452_1_1069)) (ec85815_4452_1_701 ec85815_4452_1_61 ec85815_4452_1_370 (nat_lit 12800) (ec85815_4452_1_680 ec85815_4452_1_63 ec85815_4452_1_61 ec85815_4452_1_439 ec85815_4452_1_683)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec85815_4452_1_146 ec85815_4452_1_769 (Nat.add ec85815_4452_1_568 ec85815_4452_1_597) ec85815_4452_1_190 ec85815_4452_1_122 (Nat.mul (nat_lit 20493) ec85815_4452_1_252) (Nat.mul (nat_lit 12800) ec85815_4452_1_298) (ec85815_4452_1_840 ec85815_4452_1_111 ec85815_4452_1_252 (nat_lit 20493) (ec85815_4452_1_828 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec85815_4452_1_1199)) (ec85815_4452_1_838 ec85815_4452_1_61 ec85815_4452_1_298 (nat_lit 12800) (ec85815_4452_1_830 ec85815_4452_1_16 ec85815_4452_1_61 ec85815_4452_1_324 ec85815_4452_1_1131)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4452_1_835 ec85815_4452_1_568 ec85815_4452_1_597 Bool.true Bool.false (ec85815_4452_1_845 ec85815_4452_1_521 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4452_1_835 ec85815_4452_1_197 ec85815_4452_1_474 ec85815_4452_1_303 ec85815_4452_1_389 (ec85815_4452_1_838 ec85815_4452_1_111 ec85815_4452_1_257 (nat_lit 69) (ec85815_4452_1_830 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec85815_4452_1_1199)) (ec85815_4452_1_840 ec85815_4452_1_455 ec85815_4452_1_358 (nat_lit 100) (ec85815_4452_1_828 ec85815_4452_1_67 ec85815_4452_1_455 ec85815_4452_1_445 ec85815_4452_1_829)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec85815_4452_1_845 ec85815_4452_1_546 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec85815_4452_1_835 ec85815_4452_1_478 ec85815_4452_1_103 ec85815_4452_1_385 ec85815_4452_1_363 (ec85815_4452_1_838 ec85815_4452_1_455 ec85815_4452_1_360 (nat_lit 594) (ec85815_4452_1_830 ec85815_4452_1_67 ec85815_4452_1_455 ec85815_4452_1_445 ec85815_4452_1_829)) (ec85815_4452_1_840 ec85815_4452_1_61 ec85815_4452_1_295 (nat_lit 256) (ec85815_4452_1_828 ec85815_4452_1_16 ec85815_4452_1_61 ec85815_4452_1_324 ec85815_4452_1_1131)) ec85815_4452_1_338)))))) (ec85815_4452_1_693 ec85815_4452_1_510 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_4452_1_681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_4452_1_61) ec85815_4452_1_50 ec85815_4452_1_383 ec85815_4452_1_234 (ec85815_4452_1_695 ec85815_4452_1_61 ec85815_4452_1_340 (nat_lit 6) (ec85815_4452_1_679 ec85815_4452_1_63 ec85815_4452_1_61 ec85815_4452_1_439 ec85815_4452_1_683)) (ec85815_4452_1_680 (nat_lit 1) ec85815_4452_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec85815_4452_1_1145) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 15625) (nat_lit 6) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true)))))))) (ec85815_4452_1_818 ec85815_4452_1_747 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_4452_1_811 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_117 ec85815_4452_1_50) ec85815_4452_1_52 ec85815_4452_1_583 ec85815_4452_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec85815_4452_1_811 ec85815_4452_1_117 ec85815_4452_1_50 ec85815_4452_1_431 ec85815_4452_1_313 (ec85815_4452_1_817 ec85815_4452_1_51 ec85815_4452_1_403 (nat_lit 6) (ec85815_4452_1_807 ec85815_4452_1_132 ec85815_4452_1_51 ec85815_4452_1_579 ec85815_4452_1_810)) (ec85815_4452_1_807 (nat_lit 1) ec85815_4452_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec85815_4452_1_1238)) (ec85815_4452_1_808 ec85815_4452_1_87 ec85815_4452_1_52 ec85815_4452_1_441 ec85815_4452_1_1122) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000000) (nat_lit 6) (nat_lit 2) (nat_lit 15625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))

omit hf hc in
theorem ec85815_4452_1_1452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT ec85815_4452_1_474 ec85815_4452_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_557 ec85815_4452_1_494) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1247 P m t D ec85815_4452_1_474 ec85815_4452_1_200 ec85815_4452_1_557 ec85815_4452_1_494 (ec85815_4452_1_1249 P m t D ec85815_4452_1_455 ec85815_4452_1_536 (nat_lit 100) (ec85815_4452_1_1245 P m t D ec85815_4452_1_64 ec85815_4452_1_455 (ec85815_4452_1_716 D) (ec85815_4452_1_1410 P m t D))) (ec85815_4452_1_1251 P m t D ec85815_4452_1_111 ec85815_4452_1_472 (nat_lit 70) (ec85815_4452_1_1424 P m t D))

omit hf hc in
theorem ec85815_4452_1_1453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_557 ec85815_4452_1_494) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1452 P m t D OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hf hc in
theorem ec85815_4452_1_1461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) ec85815_4452_1_1119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_809 ec85815_4452_1_1119) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1248 P m t D ec85815_4452_1_809 ec85815_4452_1_1119 Bool.true Bool.false (ec85815_4452_1_1453 P m t D)

omit hf hc in
theorem ec85815_4452_1_1462 :
    @LT.lt.{0} Real Real.instLT ec85815_4452_1_196 ec85815_4452_1_121 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec85815_4452_1_261 ec85815_4452_1_731 (Nat.add ec85815_4452_1_657 ec85815_4452_1_976) ec85815_4452_1_196 ec85815_4452_1_121 (Nat.mul (nat_lit 3519) ec85815_4452_1_359) (Nat.mul (nat_lit 256) ec85815_4452_1_394) (ec85815_4452_1_813 ec85815_4452_1_111 ec85815_4452_1_359 (nat_lit 3519) (ec85815_4452_1_808 ec85815_4452_1_18 ec85815_4452_1_111 ec85815_4452_1_226 ec85815_4452_1_1200)) (ec85815_4452_1_817 ec85815_4452_1_52 ec85815_4452_1_394 (nat_lit 256) (ec85815_4452_1_807 ec85815_4452_1_87 ec85815_4452_1_52 ec85815_4452_1_441 ec85815_4452_1_1122)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec85815_4452_1_1441

omit hf hc in
theorem ec85815_4452_1_1473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_910 ec85815_4452_1_975) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1248 P m t D ec85815_4452_1_910 ec85815_4452_1_975 Bool.false Bool.false (ec85815_4452_1_1246 P m t D ec85815_4452_1_893 Bool.false (nat_lit 4999) (ec85815_4452_1_1250 P m t D (ec85815_4452_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_582 ec85815_4452_1_602 (ec85815_4452_1_1245 P m t D ec85815_4452_1_255 (ec85815_4452_1_443 P) (ec85815_4452_1_1093 m t D) (ec85815_4452_1_1400 P m t D)) (ec85815_4452_1_1243 P m t D ec85815_4452_1_323 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1127 P m t D) (ec85815_4452_1_1397 P m t D)) (ec85815_4452_1_48 P))) (ec85815_4452_1_1246 P m t D ec85815_4452_1_961 Bool.false (nat_lit 49) (ec85815_4452_1_1250 P m t D (ec85815_4452_1_539 P) D ec85815_4452_1_642 ec85815_4452_1_696 (ec85815_4452_1_1245 P m t D ec85815_4452_1_379 (ec85815_4452_1_539 P) (ec85815_4452_1_1176 P m t D) (ec85815_4452_1_1369 P m t D)) (ec85815_4452_1_1351 P m t D) h))

omit hf hc in
theorem ec85815_4452_1_1480 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_881 (Nat.add ec85815_4452_1_287 ec85815_4452_1_347) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4452_1_881 ec85815_4452_1_196 ec85815_4452_1_121 ec85815_4452_1_287 ec85815_4452_1_347 (ec85815_4452_1_888 ec85815_4452_1_111 ec85815_4452_1_265 (nat_lit 3519) (ec85815_4452_1_885 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec85815_4452_1_1220)) (ec85815_4452_1_889 ec85815_4452_1_52 ec85815_4452_1_311 (nat_lit 256) (ec85815_4452_1_883 ec85815_4452_1_39 ec85815_4452_1_52 ec85815_4452_1_320 ec85815_4452_1_1157)) ec85815_4452_1_1462

omit hf hc in
theorem ec85815_4452_1_1485 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_881 ec85815_4452_1_541 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_881 (Nat.add ec85815_4452_1_513 ec85815_4452_1_541) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4452_1_881 ec85815_4452_1_513 ec85815_4452_1_541 Bool.true Bool.false ec85815_4452_1_1480

omit hf hc in
theorem ec85815_4452_1_1494 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_4452_1_881 (Nat.add ec85815_4452_1_513 ec85815_4452_1_541) (Bool.or Bool.true Bool.false) :=
  ec85815_4452_1_1485 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4452_1_881 ec85815_4452_1_499 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_4452_1_881 ec85815_4452_1_52 ec85815_4452_1_522 ec85815_4452_1_315 ec85815_4452_1_365 (ec85815_4452_1_885 ec85815_4452_1_39 ec85815_4452_1_52 ec85815_4452_1_320 ec85815_4452_1_1157) (ec85815_4452_1_883 ec85815_4452_1_65 ec85815_4452_1_522 ec85815_4452_1_447 ec85815_4452_1_887) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec85815_4452_1_507 Bool.false (nat_lit 1000000) (nat_lit 1) ec85815_4452_1_483)))

omit hf hc in
theorem ec85815_4452_1_1495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 368934881474191032361800) ec85815_4452_1_457 (Nat.add (Nat.add ec85815_4452_1_1256 ec85815_4452_1_1268) (Nat.mul (Nat.succ n) (Nat.add (ec85815_4452_1_460 ec85815_4452_1_160) (Nat.add ec85815_4452_1_630 ec85815_4452_1_552))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)) (Nat.add ec85815_4452_1_1256 ec85815_4452_1_1268) Bool.true → @LT.lt.{0} Real Real.instLT (ec85815_4452_1_617 t) (ec85815_4452_1_763 m t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) (Nat.add ec85815_4452_1_1256 ec85815_4452_1_1268) (ec85815_4452_1_617 t) (ec85815_4452_1_763 m t) (Nat.add ec85815_4452_1_630 ec85815_4452_1_552) (ec85815_4452_1_460 ec85815_4452_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4452_1_1241 P m t D) (ec85815_4452_1_277 t) ec85815_4452_1_465 ec85815_4452_1_630 ec85815_4452_1_552 (ec85815_4452_1_1243 P m t D ec85815_4452_1_357 (ec85815_4452_1_277 t) (ec85815_4452_1_1151 P m t D) (ec85815_4452_1_1392 P m t D)) (ec85815_4452_1_1251 P m t D ec85815_4452_1_455 ec85815_4452_1_533 (nat_lit 2) (ec85815_4452_1_1243 P m t D ec85815_4452_1_64 ec85815_4452_1_455 (ec85815_4452_1_716 D) (ec85815_4452_1_1410 P m t D)))) (ec85815_4452_1_1245 P m t D ec85815_4452_1_160 (ec85815_4452_1_763 m t) (ec85815_4452_1_922 D) (ec85815_4452_1_1404 P m t D))

omit hf hc in
theorem ec85815_4452_1_1496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 368934881474191032361800) ec85815_4452_1_457 (Nat.add (Nat.add ec85815_4452_1_1256 ec85815_4452_1_1268) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec85815_4452_1_460 ec85815_4452_1_160) (Nat.add ec85815_4452_1_630 ec85815_4452_1_552))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)) (Nat.add ec85815_4452_1_1256 ec85815_4452_1_1268) Bool.true → @LT.lt.{0} Real Real.instLT (ec85815_4452_1_617 t) (ec85815_4452_1_763 m t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1495 P m t D (nat_lit 49)

omit hf hc in
theorem ec85815_4452_1_1497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)) (Nat.add ec85815_4452_1_1256 ec85815_4452_1_1268) Bool.true → @LT.lt.{0} Real Real.instLT (ec85815_4452_1_617 t) (ec85815_4452_1_763 m t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1496 P m t D (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_4452_1_1504 :
    @LT.lt.{0} Real Real.instLT ec85815_4452_1_196 ec85815_4452_1_547 :=
  ec85815_4452_1_212 ec85815_4452_1_801 ec85815_4452_1_800 ec85815_4452_1_196 ec85815_4452_1_547 ec85815_4452_1_292 ec85815_4452_1_397 (ec85815_4452_1_889 ec85815_4452_1_111 ec85815_4452_1_246 (nat_lit 3519) (ec85815_4452_1_883 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec85815_4452_1_1220)) (ec85815_4452_1_888 ec85815_4452_1_522 ec85815_4452_1_342 (nat_lit 256) (ec85815_4452_1_885 ec85815_4452_1_65 ec85815_4452_1_522 ec85815_4452_1_447 ec85815_4452_1_887)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec85815_4452_1_1494

omit hf hc in
theorem ec85815_4452_1_1515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_898 P) (Nat.add ec85815_4452_1_371 ec85815_4452_1_386) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_898 P) ec85815_4452_1_196 ec85815_4452_1_547 ec85815_4452_1_371 ec85815_4452_1_386 (ec85815_4452_1_903 P ec85815_4452_1_111 ec85815_4452_1_315 (nat_lit 3519) (ec85815_4452_1_899 P ec85815_4452_1_39 ec85815_4452_1_111 (ec85815_4452_1_331 P) (ec85815_4452_1_1167 P))) (ec85815_4452_1_905 P ec85815_4452_1_522 ec85815_4452_1_365 (nat_lit 256) (ec85815_4452_1_901 P ec85815_4452_1_65 ec85815_4452_1_522 (ec85815_4452_1_469 P) (ec85815_4452_1_900 P))) ec85815_4452_1_1504

omit hf hc in
theorem ec85815_4452_1_1516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_898 P) ec85815_4452_1_518 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_898 P) (Nat.add ec85815_4452_1_553 ec85815_4452_1_518) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_898 P) ec85815_4452_1_553 ec85815_4452_1_518 Bool.true Bool.false (ec85815_4452_1_1515 P)

omit hf hc in
theorem ec85815_4452_1_1571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_809 ec85815_4452_1_1119) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1461 P m t D (ec85815_4452_1_1473 P m t D h)

omit hf hc in
theorem ec85815_4452_1_1828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1279 P m t D

omit hf hc in
theorem ec85815_4452_1_1831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_456 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1272 P m t D

omit hf hc in
theorem ec85815_4452_1_1832 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1275 P m t D

omit hf hc in
theorem ec85815_4452_1_1833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1248 P m t D

omit hf hc in
theorem ec85815_4452_1_1834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D

omit hf hc in
theorem ec85815_4452_1_1835 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_457 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1245 P m t D

omit hf hc in
theorem ec85815_4452_1_1837 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D

omit hf hc in
theorem ec85815_4452_1_1838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 726801716504156333752000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 726801716504156333752000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 726801716504156333752000) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_477 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1288 P m t D

omit hf hc in
theorem ec85815_4452_1_1839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 967140655691703339871371312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 967140655691703339871371312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 967140655691703339871371312) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_456 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1271 P m t D

omit hf hc in
theorem ec85815_4452_1_1840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1295 P m t D

omit hf hc in
theorem ec85815_4452_1_1841 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1297 P m t D

omit hf hc in
theorem ec85815_4452_1_1842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1277 P m t D

omit hf hc in
theorem ec85815_4452_1_1843 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 368934881474191032361800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 368934881474191032361800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 368934881474191032361800) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 368934881474191032361800) ec85815_4452_1_457 (ec85815_4452_1_1231 P m t D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_457 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1243 P m t D

omit hf hc in
theorem ec85815_4452_1_1845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1291 P m t D

omit hf hc in
theorem ec85815_4452_1_1846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1246 P m t D

omit hf hc in
theorem ec85815_4452_1_1852 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (a b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) a) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4452_1_119 P C) c) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ ec85815_4452_1_180 P C

omit hf hc in
theorem ec85815_4452_1_1863 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_1091 P C f D

omit hf hc in
theorem ec85815_4452_1_1864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_1090 P C f D

omit hf hc in
theorem ec85815_4452_1_1867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_69 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_1089 P C f D

omit hf hc in
theorem ec85815_4452_1_1869 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) ec85815_4452_1_43 (ec85815_4452_1_930 P C f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f D : Real) ↦ ec85815_4452_1_1283 P C f D

omit hf hc in
theorem ec85815_4452_1_1873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_1015 m ν t) (ec85815_4452_1_907 P C f D)) → @LT.lt.{0} Real Real.instLT (ec85815_4452_1_1865 P C f D) (ec85815_4452_1_1859 m ν t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_1015 m ν t) (ec85815_4452_1_907 P C f D))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_4452_1_1859 m ν t) (ec85815_4452_1_1865 P C f D) h

omit hf hc in
theorem ec85815_4825_1_5 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hf hc in
theorem ec85815_4825_1_11 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

omit hf hc in
theorem ec85815_4825_1_15 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate P C (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.star_rate P C

omit hf hc in
theorem ec85815_4825_1_25 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4825_1_5 P).2

omit hf hc in
theorem ec85815_4825_1_47 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_6 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4825_1_6 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_6 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4825_1_6 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4825_1_6 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_6 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_6 P) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_6 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4825_1_6 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_4825_1_6 P)

omit hf hc in
theorem ec85815_4825_1_71 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4825_1_56 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_4825_1_56 P))) (ec85815_4825_1_56 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_4825_1_56 P)

omit hf hc in
theorem ec85815_4825_1_113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_6 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4825_1_6 P) ec85815_4825_1_35)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4825_1_6 P) ec85815_4825_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_4825_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_6 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_6 P) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_6 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_4825_1_6 P) ec85815_4825_1_35) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4825_1_47 P ec85815_4825_1_35 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
theorem ec85815_4825_1_152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_124 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_124 f) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_124 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_124 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_124 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_124 f) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_124 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_124 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_124 f) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_124 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_124 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_124 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
theorem ec85815_4825_1_157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_124 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ (ec85815_4825_1_152 P f).1

omit hf hc in
theorem ec85815_4825_1_169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_119 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_119 P) → @LT.lt.{0} Real Real.instLT (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_119 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_119 P) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_119 P) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_119 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_59 P C) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_59 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_119 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_59 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_119 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_59 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4825_1_119 P) (ec85815_4825_1_59 P C)

omit hf hc in
theorem ec85815_4825_1_170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_124 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_124 f) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_124 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_124 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_124 f) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_124 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_124 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_124 f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_124 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ (ec85815_4825_1_152 P f).2.2.2.2

omit hf hc in
theorem ec85815_4825_1_176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_126 f) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_49 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_126 f) → @LT.lt.{0} Real Real.instLT (ec85815_4825_1_49 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_126 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_49 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_4825_1_126 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_4825_1_49 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_126 f) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_49 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_126 f) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_49 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_126 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_49 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_4825_1_126 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_49 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_126 f) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_126 f) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4825_1_49 P C) → @LE.le.{0} Real Real.instLE (ec85815_4825_1_49 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_126 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_49 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_126 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4825_1_49 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4825_1_126 f) (ec85815_4825_1_49 P C)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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
theorem ec27420_3653_1_89 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_82 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_82 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_3653_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec27420_3653_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_82 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_82 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_3653_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec27420_3653_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec27420_3653_1_82 P) → @LE.le.{0} Real Real.instLE (ec27420_3653_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27420_3653_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_100 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_1

omit hy in
@[reducible] noncomputable def ec27420_3653_1_109 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_18

omit hy in
@[reducible] noncomputable def ec27420_3653_1_114 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_28

omit hy in
@[reducible] noncomputable def ec27420_3653_1_115 :
    Nat :=
  Nat.mul (nat_lit 594) ec27420_3653_1_109

omit hy in
theorem ec27420_3653_1_116 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95 ec27420_3653_1_21 ec27420_3653_1_95 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95

omit hy in
theorem ec27420_3653_1_117 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec27420_3653_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95

omit hy in
theorem ec27420_3653_1_120 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec27420_3653_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec27420_3653_1_21 ec27420_3653_1_95

omit hy in
@[reducible] noncomputable def ec27420_3653_1_121 :
    Nat :=
  Nat.mul (nat_lit 6) ec27420_3653_1_114

omit hy in
@[reducible] noncomputable def ec27420_3653_1_123 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_34

omit hy in
@[reducible] noncomputable def ec27420_3653_1_128 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_43

omit hy in
@[reducible] noncomputable def ec27420_3653_1_129 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_47

omit hy in
@[reducible] noncomputable def ec27420_3653_1_132 :
    Nat :=
  Nat.mul (nat_lit 6) ec27420_3653_1_128

omit hy in
@[reducible] noncomputable def ec27420_3653_1_133 :
    Nat :=
  Nat.mul (nat_lit 385) ec27420_3653_1_129

omit hy in
@[reducible] noncomputable def ec27420_3653_1_135 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_49

omit hy in
@[reducible] noncomputable def ec27420_3653_1_137 :
    Nat :=
  Nat.mul (nat_lit 65536) ec27420_3653_1_135

omit hy in
@[reducible] noncomputable def ec27420_3653_1_153 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_75

omit hy in
@[reducible] noncomputable def ec27420_3653_1_154 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_76

omit hy in
@[reducible] noncomputable def ec27420_3653_1_156 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_84

omit hy in
@[reducible] noncomputable def ec27420_3653_1_159 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_87

omit hy in
@[reducible] noncomputable def ec27420_3653_1_162 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_91

omit hy in
@[reducible] noncomputable def ec27420_3653_1_170 :
    Nat :=
  Nat.add ec27420_3653_1_121 ec27420_3653_1_123

omit hy in
@[reducible] noncomputable def ec27420_3653_1_187 :
    Nat :=
  Nat.add ec27420_3653_1_156 ec27420_3653_1_133

omit hy in
theorem ec27420_3653_1_235 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec27420_3653_1_230 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


