-- Prove2me | Definitions.hex_9b.hex_c0.Def_OAIQ844VE492
-- name    : OAIQ844VE492
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T02:40:58.289236+00:00
-- url     : https://prove2.me/theorems/9bc0d9b0-4429-5956-8026-0ed4408bd0fe
-- title:
--   Definitions bundle OAIQ844VE492 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 123 declarations of OpenAI's Lean: 28 definitions and 95 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_143`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_151`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_97`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1308`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_1348`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_283`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_354`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_390`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_398`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_528`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_534`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_563`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_564`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_603`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_652`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_689`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_777`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_924`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4452_1_939`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE486`, `OAIQ844VE487` and `OAIQ844VE488` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE497`, `OAIQ844VE498`, `OAIQ844VE499`, `OAIQ844VE500` and `OAIQ844VE501`.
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

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_4452_1_283 :
    Nat :=
  ec85815_4452_1_209 ec85815_4452_1_47

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_325 :
    Nat :=
  ec85815_4452_1_205 ec85815_4452_1_47

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_354 :
    Nat :=
  ec85815_4452_1_205 ec85815_4452_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_390 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_4452_1_354

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_398 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_4452_1_362

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_528 :
    Nat :=
  Nat.add ec85815_4452_1_390 ec85815_4452_1_283

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_534 :
    Nat :=
  Nat.add ec85815_4452_1_282 ec85815_4452_1_398

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_563 :
    Nat :=
  ec85815_4452_1_21 ec85815_4452_1_528

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_564 :
    Nat :=
  ec85815_4452_1_35 ec85815_4452_1_534

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_603 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec85815_4452_1_590

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_652 :
    Nat :=
  ec85815_4452_1_565 ec85815_4452_1_136

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_689 :
    Nat :=
  ec85815_4452_1_461 ec85815_4452_1_418

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_777 :
    Nat :=
  ec85815_4452_1_570 ec85815_4452_1_423

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_924 :
    Nat :=
  Nat.add ec85815_4452_1_603 ec85815_4452_1_652

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_939 :
    Nat :=
  ec85815_4452_1_10 ec85815_4452_1_924

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1184 :
    Nat :=
  Nat.add ec85815_4452_1_1106 ec85815_4452_1_939

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1207 :
    Nat :=
  Nat.add ec85815_4452_1_1050 ec85815_4452_1_1107

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1308 :
    Nat :=
  Nat.add ec85815_4452_1_1184 ec85815_4452_1_1207

omit hf hc in
theorem ec85815_4452_1_1337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) ec85815_4452_1_111 ec85815_4452_1_571 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec85815_4452_1_111) (Nat.mul n ec85815_4452_1_571) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1330 P m t D ec85815_4452_1_111 ec85815_4452_1_571

omit hf hc in
@[reducible] noncomputable def ec85815_4452_1_1348 :
    Nat :=
  Nat.add ec85815_4452_1_1301 ec85815_4452_1_1308

omit hf hc in
theorem ec85815_4452_1_1355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_418 (ec85815_4452_1_1229 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1270 P m t D ec85815_4452_1_418 (ec85815_4452_1_569 m) (ec85815_4452_1_1229 P m t D) (ec85815_4452_1_1269 P m t D)

omit hf hc in
theorem ec85815_4452_1_1358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_452 (ec85815_4452_1_1240 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_452 (ec85815_4452_1_542 P) (ec85815_4452_1_1240 P m t D) (ec85815_4452_1_1286 P m t D)

omit hf hc in
theorem ec85815_4452_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_1375 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_527 (ec85815_4452_1_1307 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_527 (ec85815_4452_1_569 m) (ec85815_4452_1_1307 P m t D) (ec85815_4452_1_1319 P m t D)

omit hf hc in
theorem ec85815_4452_1_1390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_411 (ec85815_4452_1_1218 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1270 P m t D ec85815_4452_1_411 (ec85815_4452_1_207 t) (ec85815_4452_1_1218 P m t D) (ec85815_4452_1_1355 P m t D)

omit hf hc in
theorem ec85815_4452_1_1391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_430 (ec85815_4452_1_1219 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_430 (ec85815_4452_1_572 P) (ec85815_4452_1_1219 P m t D) (ec85815_4452_1_1358 P m t D)

omit hf hc in
theorem ec85815_4452_1_1394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_396 (ec85815_4452_1_1204 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1270 P m t D ec85815_4452_1_396 D (ec85815_4452_1_1204 P m t D) (ec85815_4452_1_1390 P m t D)

omit hf hc in
theorem ec85815_4452_1_1395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_409 (ec85815_4452_1_1202 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_409 D (ec85815_4452_1_1202 P m t D) (ec85815_4452_1_1391 P m t D)

omit hf hc in
theorem ec85815_4452_1_1398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_496 (ec85815_4452_1_1284 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_496 (ec85815_4452_1_763 m t) (ec85815_4452_1_1284 P m t D) (ec85815_4452_1_1388 P m t D)

omit hf hc in
theorem ec85815_4452_1_1399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_341 (ec85815_4452_1_1175 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1270 P m t D ec85815_4452_1_341 (ec85815_4452_1_539 P) (ec85815_4452_1_1175 P m t D) (ec85815_4452_1_1394 P m t D)

omit hf hc in
theorem ec85815_4452_1_1402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_382 (ec85815_4452_1_1173 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_382 (ec85815_4452_1_539 P) (ec85815_4452_1_1173 P m t D) (ec85815_4452_1_1395 P m t D)

omit hf hc in
theorem ec85815_4452_1_1403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_322 (ec85815_4452_1_1163 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1270 P m t D ec85815_4452_1_322 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1163 P m t D) (ec85815_4452_1_1399 P m t D)

omit hf hc in
theorem ec85815_4452_1_1405 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_471 (ec85815_4452_1_1253 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_471 (ec85815_4452_1_734 m t) (ec85815_4452_1_1253 P m t D) (ec85815_4452_1_1398 P m t D)

omit hf hc in
theorem ec85815_4452_1_1406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (ec85815_4452_1_734 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_556 ec85815_4452_1_471) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1321 P m t D ec85815_4452_1_471 (ec85815_4452_1_734 m t) (ec85815_4452_1_1253 P m t D) (ec85815_4452_1_1398 P m t D)

omit hf hc in
theorem ec85815_4452_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_361 (ec85815_4452_1_1156 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_361 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1156 P m t D) (ec85815_4452_1_1402 P m t D)

omit hf hc in
theorem ec85815_4452_1_1411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_237 (ec85815_4452_1_1120 m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1270 P m t D ec85815_4452_1_237 (ec85815_4452_1_443 P) (ec85815_4452_1_1120 m t D) (ec85815_4452_1_1403 P m t D)

omit hf hc in
theorem ec85815_4452_1_1412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_317 (ec85815_4452_1_1112 m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_317 (ec85815_4452_1_443 P) (ec85815_4452_1_1112 m t D) (ec85815_4452_1_1408 P m t D)

omit hf hc in
theorem ec85815_4452_1_1414 :
    ∀ (m : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_569 m) :=
  fun (m : Nat) ↦ ec85815_4452_1_253 (ec85815_4452_1_920 m) (ec85815_4452_1_374 ec85815_4452_1_757) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_569 m) (nat_lit 0) ec85815_4452_1_343 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_963 m)) (ec85815_4452_1_956 m ec85815_4452_1_85 (ec85815_4452_1_569 m) (ec85815_4452_1_608 m) (ec85815_4452_1_960 m)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_4452_1_965 m ec85815_4452_1_372 ec85815_4452_1_757 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_963 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_415 (nat_lit 0) ec85815_4452_1_308 (ec85815_4452_1_966 m) (ec85815_4452_1_954 m ec85815_4452_1_17 ec85815_4452_1_415 (ec85815_4452_1_227 m) (ec85815_4452_1_1195 m)) (ec85815_4452_1_149 ec85815_4452_1_638 (Nat.add ec85815_4452_1_337 ec85815_4452_1_429) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_415 (nat_lit 0) ec85815_4452_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_4452_1_704) (ec85815_4452_1_705 ec85815_4452_1_17 ec85815_4452_1_415 ec85815_4452_1_290 ec85815_4452_1_707) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_4452_1_704 ec85815_4452_1_337 ec85815_4452_1_429 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_4452_1_704 ec85815_4452_1_220 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4452_1_704 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 (nat_lit 0) ec85815_4452_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_4452_1_704) (ec85815_4452_1_706 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec85815_4452_1_1082) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_4452_1_704 ec85815_4452_1_193 ec85815_4452_1_415 ec85815_4452_1_269 ec85815_4452_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_4452_1_704 ec85815_4452_1_111 ec85815_4452_1_131 (nat_lit 2) (ec85815_4452_1_705 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec85815_4452_1_1082)) (ec85815_4452_1_706 ec85815_4452_1_17 ec85815_4452_1_415 ec85815_4452_1_290 ec85815_4452_1_707) ec85815_4452_1_576)))) (ec85815_4452_1_965 m ec85815_4452_1_301 ec85815_4452_1_624 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_963 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_57 m) (nat_lit 0) ec85815_4452_1_217 (ec85815_4452_1_966 m) (ec85815_4452_1_954 m (nat_lit 1) (ec85815_4452_1_57 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_4452_1_1264 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_963 m) (ec85815_4452_1_490 m) (ec85815_4452_1_569 m) ec85815_4452_1_450 ec85815_4452_1_348 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_4452_1_963 m) ec85815_4452_1_415 (ec85815_4452_1_57 m) ec85815_4452_1_296 ec85815_4452_1_254 (ec85815_4452_1_956 m ec85815_4452_1_17 ec85815_4452_1_415 (ec85815_4452_1_227 m) (ec85815_4452_1_1195 m)) (ec85815_4452_1_956 m (nat_lit 1) (ec85815_4452_1_57 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_4452_1_1264 m))) (ec85815_4452_1_954 m ec85815_4452_1_85 (ec85815_4452_1_569 m) (ec85815_4452_1_608 m) (ec85815_4452_1_960 m)) (ec85815_4452_1_489 m))))

omit hf hc in
theorem ec85815_4452_1_1415 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_451 (ec85815_4452_1_1222 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_451 (ec85815_4452_1_530 D) (ec85815_4452_1_1222 P m t D) (ec85815_4452_1_1405 P m t D)

omit hf hc in
theorem ec85815_4452_1_1418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_158 (ec85815_4452_1_1020 m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1270 P m t D ec85815_4452_1_158 (ec85815_4452_1_763 m t) (ec85815_4452_1_1020 m t D) (ec85815_4452_1_1411 P m t D)

omit hf hc in
theorem ec85815_4452_1_1421 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_216 (ec85815_4452_1_1094 m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_216 (ec85815_4452_1_97 m) (ec85815_4452_1_1094 m t D) (ec85815_4452_1_1412 P m t D)

omit hf hc in
theorem ec85815_4452_1_1422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)) (ec85815_4452_1_734 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_456 ec85815_4452_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1271 P m t D ec85815_4452_1_74 (ec85815_4452_1_734 m t) (ec85815_4452_1_719 D) (ec85815_4452_1_1418 P m t D)

omit hf hc in
theorem ec85815_4452_1_1423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_74 (ec85815_4452_1_719 D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1270 P m t D ec85815_4452_1_74 (ec85815_4452_1_734 m t) (ec85815_4452_1_719 D) (ec85815_4452_1_1418 P m t D)

omit hf hc in
theorem ec85815_4452_1_1425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_423 (ec85815_4452_1_1201 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_423 (ec85815_4452_1_57 m) (ec85815_4452_1_1201 P m t D) (ec85815_4452_1_1415 P m t D)

omit hf hc in
theorem ec85815_4452_1_1426 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_130 (ec85815_4452_1_927 D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_130 (ec85815_4452_1_763 m t) (ec85815_4452_1_927 D) (ec85815_4452_1_1421 P m t D)

omit hf hc in
theorem ec85815_4452_1_1427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_3 ec85815_4452_1_297 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1270 P m t D ec85815_4452_1_3 (ec85815_4452_1_530 D) ec85815_4452_1_297 (ec85815_4452_1_1423 P m t D)

omit hf hc in
theorem ec85815_4452_1_1428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)) ec85815_4452_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_456 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1271 P m t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 967140655691703339871371312)) (ec85815_4452_1_1427 P m t D)

omit hf hc in
theorem ec85815_4452_1_1429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_90 (ec85815_4452_1_714 D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_90 ec85815_4452_1_455 (ec85815_4452_1_714 D) (ec85815_4452_1_1426 P m t D)

omit hf hc in
theorem ec85815_4452_1_1430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_401 (ec85815_4452_1_1182 P m D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_401 (ec85815_4452_1_207 t) (ec85815_4452_1_1182 P m D) (ec85815_4452_1_1425 P m t D)

omit hf hc in
theorem ec85815_4452_1_1431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) ec85815_4452_1_29 ec85815_4452_1_286 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1285 P m t D ec85815_4452_1_29 (ec85815_4452_1_530 D) ec85815_4452_1_286 (ec85815_4452_1_1429 P m t D)

omit hf hc in
theorem ec85815_4452_1_1432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)) ec85815_4452_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_477 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1287 P m t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 726801716504156333752000)) (ec85815_4452_1_1431 P m t D)

omit hf hc in
theorem ec85815_4452_1_1433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_388 (ec85815_4452_1_1172 P m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_388 D (ec85815_4452_1_1172 P m) (ec85815_4452_1_1430 P m t D)

omit hf hc in
theorem ec85815_4452_1_1435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_355 (ec85815_4452_1_1118 P m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_355 (ec85815_4452_1_539 P) (ec85815_4452_1_1118 P m) (ec85815_4452_1_1433 P m t D)

omit hf hc in
theorem ec85815_4452_1_1436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_293 (ec85815_4452_1_1048 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_293 (ec85815_4452_1_594 m) (ec85815_4452_1_1048 P) (ec85815_4452_1_1435 P m t D)

omit hf hc in
theorem ec85815_4452_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_224 (ec85815_4452_1_1008 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_224 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1008 P) (ec85815_4452_1_1436 P m t D)

omit hf hc in
theorem ec85815_4452_1_1439 :
    ∀ (m : Nat) (t : Int), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_734 m t) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_253 (ec85815_4452_1_1037 m t) (Nat.add ec85815_4452_1_392 ec85815_4452_1_775) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_734 m t) (nat_lit 0) ec85815_4452_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_1064 m t)) (ec85815_4452_1_1070 m t (nat_lit 1) (ec85815_4452_1_734 m t) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_4452_1_1310 m t)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_4452_1_1077 m t ec85815_4452_1_392 ec85815_4452_1_775 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_1064 m t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_569 m) (nat_lit 0) ec85815_4452_1_348 (ec85815_4452_1_1078 m t) (ec85815_4452_1_1067 m t ec85815_4452_1_85 (ec85815_4452_1_569 m) (ec85815_4452_1_879 m t) (ec85815_4452_1_1066 m t)) (ec85815_4452_1_1414 m)) (ec85815_4452_1_1077 m t ec85815_4452_1_372 ec85815_4452_1_623 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_1064 m t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_207 t) (nat_lit 0) ec85815_4452_1_308 (ec85815_4452_1_1078 m t) (ec85815_4452_1_1067 m t ec85815_4452_1_17 (ec85815_4452_1_207 t) (ec85815_4452_1_784 m t) (ec85815_4452_1_1257 m t)) (ec85815_4452_1_125 t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_1064 m t) (ec85815_4452_1_661 m t) (ec85815_4452_1_734 m t) ec85815_4452_1_501 ec85815_4452_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_4452_1_1064 m t) (ec85815_4452_1_569 m) (ec85815_4452_1_207 t) ec85815_4452_1_343 ec85815_4452_1_296 (ec85815_4452_1_1070 m t ec85815_4452_1_85 (ec85815_4452_1_569 m) (ec85815_4452_1_879 m t) (ec85815_4452_1_1066 m t)) (ec85815_4452_1_1070 m t ec85815_4452_1_17 (ec85815_4452_1_207 t) (ec85815_4452_1_784 m t) (ec85815_4452_1_1257 m t))) (ec85815_4452_1_1067 m t (nat_lit 1) (ec85815_4452_1_734 m t) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec85815_4452_1_1310 m t)) (ec85815_4452_1_660 m t))))

omit hf hc in
theorem ec85815_4452_1_1440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_136 ec85815_4452_1_884 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_136 (ec85815_4452_1_443 P) ec85815_4452_1_884 (ec85815_4452_1_1438 P m t D)

omit hf hc in
theorem ec85815_4452_1_1442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_82 ec85815_4452_1_627 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_82 ec85815_4452_1_455 ec85815_4452_1_627 (ec85815_4452_1_1440 P m t D)

omit hf hc in
theorem ec85815_4452_1_1444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) ec85815_4452_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_556 ec85815_4452_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1321 P m t D ec85815_4452_1_82 ec85815_4452_1_455 ec85815_4452_1_627 (ec85815_4452_1_1440 P m t D)

omit hf hc in
theorem ec85815_4452_1_1445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_4452_1_926) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1295 P m t D ec85815_4452_1_926 Bool.false (nat_lit 49) (ec85815_4452_1_1294 P m t D (ec85815_4452_1_11 D) (ec85815_4452_1_530 D) ec85815_4452_1_713 ec85815_4452_1_523 (ec85815_4452_1_1290 P m t D D ec85815_4452_1_698 (nat_lit 2) (ec85815_4452_1_1288 P m t D ec85815_4452_1_409 D (ec85815_4452_1_1202 P m t D) (ec85815_4452_1_1391 P m t D))) (ec85815_4452_1_1287 P m t D ec85815_4452_1_29 (ec85815_4452_1_530 D) ec85815_4452_1_286 (ec85815_4452_1_1429 P m t D)) (ec85815_4452_1_843 D))

omit hf hc in
theorem ec85815_4452_1_1446 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (ec85815_4452_1_539 P) ec85815_4452_1_718 → @Eq.{1} Real (ec85815_4452_1_539 P) (ec85815_4452_1_49 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_694 ec85815_4452_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1329 P m t D (ec85815_4452_1_49 P) (ec85815_4452_1_539 P) ec85815_4452_1_694 ec85815_4452_1_718 (ec85815_4452_1_1324 P m t D (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_662 (nat_lit 100) (ec85815_4452_1_1318 P m t D ec85815_4452_1_224 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1008 P) (ec85815_4452_1_1436 P m t D)))

omit hf hc in
theorem ec85815_4452_1_1451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT (ec85815_4452_1_530 D) (ec85815_4452_1_763 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_512 ec85815_4452_1_549) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1280 P m t D (ec85815_4452_1_530 D) (ec85815_4452_1_763 m t) ec85815_4452_1_512 ec85815_4452_1_549 (ec85815_4452_1_1272 P m t D ec85815_4452_1_3 (ec85815_4452_1_530 D) ec85815_4452_1_297 (ec85815_4452_1_1423 P m t D)) (ec85815_4452_1_1271 P m t D ec85815_4452_1_158 (ec85815_4452_1_763 m t) (ec85815_4452_1_1020 m t D) (ec85815_4452_1_1411 P m t D))

omit hf hc in
theorem ec85815_4452_1_1454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT ec85815_4452_1_208 (ec85815_4452_1_443 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_511 ec85815_4452_1_587) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1280 P m t D ec85815_4452_1_208 (ec85815_4452_1_443 P) ec85815_4452_1_511 ec85815_4452_1_587 (ec85815_4452_1_1279 P m t D ec85815_4452_1_111 ec85815_4452_1_473 (nat_lit 18446744073709551616) (ec85815_4452_1_1272 P m t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 967140655691703339871371312)) (ec85815_4452_1_1427 P m t D))) (ec85815_4452_1_1271 P m t D ec85815_4452_1_237 (ec85815_4452_1_443 P) (ec85815_4452_1_1120 m t D) (ec85815_4452_1_1403 P m t D))

omit hf hc in
theorem ec85815_4452_1_1455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_415) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_556 ec85815_4452_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1318 P m t D ec85815_4452_1_19 ec85815_4452_1_415 ec85815_4452_1_326 (ec85815_4452_1_1442 P m t D)

omit hf hc in
theorem ec85815_4452_1_1456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) ec85815_4452_1_19 ec85815_4452_1_326 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1320 P m t D ec85815_4452_1_19 ec85815_4452_1_415 ec85815_4452_1_326 (ec85815_4452_1_1442 P m t D)

omit hf hc in
theorem ec85815_4452_1_1459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec85815_4452_1_455) (Nat.mul (nat_lit 1) ec85815_4452_1_622) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1330 P m t D ec85815_4452_1_455 ec85815_4452_1_622 (nat_lit 1) (ec85815_4452_1_1444 P m t D)

omit hf hc in
theorem ec85815_4452_1_1460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT (ec85815_4452_1_278 t) (ec85815_4452_1_734 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_776 ec85815_4452_1_795) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1322 P m t D (ec85815_4452_1_278 t) (ec85815_4452_1_734 m t) ec85815_4452_1_776 ec85815_4452_1_795 (ec85815_4452_1_1324 P m t D (ec85815_4452_1_207 t) ec85815_4452_1_753 (nat_lit 4) (ec85815_4452_1_1318 P m t D ec85815_4452_1_401 (ec85815_4452_1_207 t) (ec85815_4452_1_1182 P m D) (ec85815_4452_1_1425 P m t D))) (ec85815_4452_1_1406 P m t D)

omit hf hc in
theorem ec85815_4452_1_1463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) ec85815_4452_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_556 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1321 P m t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131138340667974379114800)) (ec85815_4452_1_1456 P m t D)

omit hf hc in
theorem ec85815_4452_1_1465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) ec85815_4452_1_193 ec85815_4452_1_599 → @Eq.{1} Real ec85815_4452_1_415 ec85815_4452_1_193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_612 ec85815_4452_1_599) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1328 P m t D ec85815_4452_1_415 ec85815_4452_1_193 ec85815_4452_1_612 ec85815_4452_1_599 (ec85815_4452_1_1455 P m t D)

omit hf hc in
theorem ec85815_4452_1_1468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1289 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_97 m) ec85815_4452_1_465) (Nat.add ec85815_4452_1_604 ec85815_4452_1_575) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4452_1_1289 P m t D) (ec85815_4452_1_97 m) ec85815_4452_1_465 ec85815_4452_1_604 ec85815_4452_1_575 (ec85815_4452_1_1287 P m t D ec85815_4452_1_216 (ec85815_4452_1_97 m) (ec85815_4452_1_1094 m t D) (ec85815_4452_1_1412 P m t D)) (ec85815_4452_1_1292 P m t D ec85815_4452_1_455 ec85815_4452_1_555 (nat_lit 2) (ec85815_4452_1_1287 P m t D ec85815_4452_1_90 ec85815_4452_1_455 (ec85815_4452_1_714 D) (ec85815_4452_1_1426 P m t D)))

omit hf hc in
theorem ec85815_4452_1_1469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (Nat.add (Nat.add ec85815_4452_1_1332 ec85815_4452_1_1348) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec85815_4452_1_777) ec85815_4452_1_795)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (Nat.add ec85815_4452_1_1332 ec85815_4452_1_1348) s → @LE.le.{0} Real Real.instLE (ec85815_4452_1_734 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4452_1_57 m)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D) (Nat.add ec85815_4452_1_1332 ec85815_4452_1_1348) (ec85815_4452_1_734 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4452_1_57 m)) ec85815_4452_1_795 (Nat.mul (nat_lit 4) ec85815_4452_1_777) (ec85815_4452_1_1406 P m t D) (ec85815_4452_1_1324 P m t D (ec85815_4452_1_57 m) ec85815_4452_1_777 (nat_lit 4) (ec85815_4452_1_1318 P m t D ec85815_4452_1_423 (ec85815_4452_1_57 m) (ec85815_4452_1_1201 P m t D) (ec85815_4452_1_1415 P m t D)))

omit hf hc in
theorem ec85815_4452_1_1470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (Nat.add (Nat.add ec85815_4452_1_1332 ec85815_4452_1_1348) (Nat.mul (Nat.succ (nat_lit 74)) (Nat.add (Nat.mul (nat_lit 4) ec85815_4452_1_777) ec85815_4452_1_795)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (Nat.add ec85815_4452_1_1332 ec85815_4452_1_1348) s → @LE.le.{0} Real Real.instLE (ec85815_4452_1_734 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4452_1_57 m)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1469 P m t D (nat_lit 74)

omit hf hc in
theorem ec85815_4452_1_1471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (Nat.add ec85815_4452_1_1332 ec85815_4452_1_1348) s → @LE.le.{0} Real Real.instLE (ec85815_4452_1_734 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4452_1_57 m)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1470 P m t D (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_4452_1_1472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (Nat.add ec85815_4452_1_1332 ec85815_4452_1_1348) Bool.true → @LE.le.{0} Real Real.instLE (ec85815_4452_1_734 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec85815_4452_1_57 m)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1471 P m t D Bool.true

omit hf hc in
theorem ec85815_4452_1_1474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1273 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_734 m t) ec85815_4452_1_202) (Nat.add ec85815_4452_1_529 ec85815_4452_1_509) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1274 P m t D (ec85815_4452_1_734 m t) ec85815_4452_1_202 ec85815_4452_1_529 ec85815_4452_1_509 (ec85815_4452_1_1422 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4452_1_1273 P m t D) ec85815_4452_1_111 ec85815_4452_1_484 (nat_lit 1048576) (ec85815_4452_1_1428 P m t D))

omit hf hc in
theorem ec85815_4452_1_1475 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT ec85815_4452_1_208 (ec85815_4452_1_443 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_531 ec85815_4452_1_633) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1293 P m t D ec85815_4452_1_208 (ec85815_4452_1_443 P) ec85815_4452_1_531 ec85815_4452_1_633 (ec85815_4452_1_1290 P m t D ec85815_4452_1_111 ec85815_4452_1_503 (nat_lit 18446744073709551616) (ec85815_4452_1_1288 P m t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 726801716504156333752000)) (ec85815_4452_1_1431 P m t D))) (ec85815_4452_1_1287 P m t D ec85815_4452_1_317 (ec85815_4452_1_443 P) (ec85815_4452_1_1112 m t D) (ec85815_4452_1_1408 P m t D))

omit hf hc in
theorem ec85815_4452_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_4452_1_111) (Nat.mul (nat_lit 2) ec85815_4452_1_571) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1337 P m t D (nat_lit 2) (ec85815_4452_1_1463 P m t D)

omit hf hc in
theorem ec85815_4452_1_1486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT (ec85815_4452_1_530 D) (ec85815_4452_1_763 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_526 ec85815_4452_1_585) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1293 P m t D (ec85815_4452_1_530 D) (ec85815_4452_1_763 m t) ec85815_4452_1_526 ec85815_4452_1_585 (ec85815_4452_1_1288 P m t D ec85815_4452_1_29 (ec85815_4452_1_530 D) ec85815_4452_1_286 (ec85815_4452_1_1429 P m t D)) (ec85815_4452_1_1287 P m t D ec85815_4452_1_130 (ec85815_4452_1_763 m t) (ec85815_4452_1_927 D) (ec85815_4452_1_1421 P m t D))

omit hf hc in
theorem ec85815_4452_1_1489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_530 D) (ec85815_4452_1_11 D) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_746 ec85815_4452_1_786) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1329 P m t D (ec85815_4452_1_11 D) (ec85815_4452_1_530 D) ec85815_4452_1_746 ec85815_4452_1_786 (ec85815_4452_1_1324 P m t D D ec85815_4452_1_737 (nat_lit 2) (ec85815_4452_1_1318 P m t D ec85815_4452_1_388 D (ec85815_4452_1_1172 P m) (ec85815_4452_1_1430 P m t D))) (ec85815_4452_1_1321 P m t D ec85815_4452_1_451 (ec85815_4452_1_530 D) (ec85815_4452_1_1222 P m t D) (ec85815_4452_1_1405 P m t D))

omit hf hc in
theorem ec85815_4452_1_1508 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT ec85815_4452_1_474 ec85815_4452_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_584 ec85815_4452_1_520) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1293 P m t D ec85815_4452_1_474 ec85815_4452_1_200 ec85815_4452_1_584 ec85815_4452_1_520 (ec85815_4452_1_1290 P m t D ec85815_4452_1_455 ec85815_4452_1_558 (nat_lit 100) (ec85815_4452_1_1288 P m t D ec85815_4452_1_90 ec85815_4452_1_455 (ec85815_4452_1_714 D) (ec85815_4452_1_1426 P m t D))) (ec85815_4452_1_1292 P m t D ec85815_4452_1_111 ec85815_4452_1_493 (nat_lit 70) (ec85815_4452_1_1432 P m t D))

omit hf hc in
theorem ec85815_4452_1_1509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_584 ec85815_4452_1_520) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1508 P m t D OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hf hc in
theorem ec85815_4452_1_1518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_1007 ec85815_4452_1_937) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1291 P m t D ec85815_4452_1_1007 ec85815_4452_1_937 Bool.false Bool.false (ec85815_4452_1_1295 P m t D ec85815_4452_1_998 Bool.false (nat_lit 49) (ec85815_4452_1_1296 P m t D (ec85815_4452_1_572 P) (ec85815_4452_1_542 P) ec85815_4452_1_717 ec85815_4452_1_738 (ec85815_4452_1_1288 P m t D ec85815_4452_1_430 (ec85815_4452_1_572 P) (ec85815_4452_1_1219 P m t D) (ec85815_4452_1_1358 P m t D)) (ec85815_4452_1_1287 P m t D ec85815_4452_1_452 (ec85815_4452_1_542 P) (ec85815_4452_1_1240 P m t D) (ec85815_4452_1_1286 P m t D)) (ec85815_4452_1_562 P))) (ec85815_4452_1_1445 P m t D)

omit hf hc in
theorem ec85815_4452_1_1519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (ec85815_4452_1_539 P) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_710 ec85815_4452_1_736) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1326 P m t D (ec85815_4452_1_539 P) D ec85815_4452_1_710 ec85815_4452_1_736 (ec85815_4452_1_1318 P m t D ec85815_4452_1_355 (ec85815_4452_1_539 P) (ec85815_4452_1_1118 P m) (ec85815_4452_1_1433 P m t D)) (ec85815_4452_1_1321 P m t D ec85815_4452_1_388 D (ec85815_4452_1_1172 P m) (ec85815_4452_1_1430 P m t D))

omit hf hc in
theorem ec85815_4452_1_1520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_710 ec85815_4452_1_736) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1519 P m t D h

omit hf hc in
theorem ec85815_4452_1_1524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 26214399)) ec85815_4452_1_999) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_999 Bool.false (nat_lit 26214399) (ec85815_4452_1_1520 P m t D h)

omit hf hc in
theorem ec85815_4452_1_1525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_544 ec85815_4452_1_911) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1277 P m t D ec85815_4452_1_544 ec85815_4452_1_911 Bool.true Bool.false (ec85815_4452_1_1275 P m t D ec85815_4452_1_495 Bool.true (nat_lit 241785163922925834940186623) (ec85815_4452_1_1280 P m t D OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 (nat_lit 0) ec85815_4452_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1273 P m t D)) (ec85815_4452_1_1428 P m t D) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec85815_4452_1_1275 P m t D ec85815_4452_1_894 Bool.false (nat_lit 13107199) (ec85815_4452_1_1276 P m t D (ec85815_4452_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_573 ec85815_4452_1_601 (ec85815_4452_1_1272 P m t D ec85815_4452_1_237 (ec85815_4452_1_443 P) (ec85815_4452_1_1120 m t D) (ec85815_4452_1_1403 P m t D)) (ec85815_4452_1_1271 P m t D ec85815_4452_1_322 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1163 P m t D) (ec85815_4452_1_1399 P m t D)) (ec85815_4452_1_48 P)))

omit hf hc in
theorem ec85815_4452_1_1529 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_1076 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1009 ec85815_4452_1_1076) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_1009 ec85815_4452_1_1076 Bool.false Bool.true (ec85815_4452_1_1524 P m t D h)

omit hf hc in
theorem ec85815_4452_1_1530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) ec85815_4452_1_1181 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_1032 ec85815_4452_1_1181) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1277 P m t D ec85815_4452_1_1032 ec85815_4452_1_1181 Bool.true Bool.true (ec85815_4452_1_1525 P m t D)

omit hf hc in
theorem ec85815_4452_1_1534 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4452_1_763 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_734 m t) ec85815_4452_1_202) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_589 ec85815_4452_1_797) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1280 P m t D (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4452_1_763 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_734 m t) ec85815_4452_1_202) ec85815_4452_1_589 ec85815_4452_1_797 (ec85815_4452_1_1279 P m t D (ec85815_4452_1_763 m t) ec85815_4452_1_550 (nat_lit 65536) (ec85815_4452_1_1272 P m t D ec85815_4452_1_158 (ec85815_4452_1_763 m t) (ec85815_4452_1_1020 m t D) (ec85815_4452_1_1411 P m t D))) (ec85815_4452_1_1474 P m t D)

omit hf hc in
theorem ec85815_4452_1_1535 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (ec85815_4452_1_763 m t) (ec85815_4452_1_154 m ec85815_4452_1_465) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_574 ec85815_4452_1_892) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1297 P m t D (ec85815_4452_1_763 m t) (ec85815_4452_1_154 m ec85815_4452_1_465) ec85815_4452_1_574 ec85815_4452_1_892 (ec85815_4452_1_1288 P m t D ec85815_4452_1_130 (ec85815_4452_1_763 m t) (ec85815_4452_1_927 D) (ec85815_4452_1_1421 P m t D)) (ec85815_4452_1_1468 P m t D)

omit hf hc in
theorem ec85815_4452_1_1539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_539 P) (ec85815_4452_1_49 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_694 ec85815_4452_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1446 P m t D (ec85815_4452_1_1321 P m t D ec85815_4452_1_355 (ec85815_4452_1_539 P) (ec85815_4452_1_1118 P m) (ec85815_4452_1_1433 P m t D))

omit hf hc in
theorem ec85815_4452_1_1540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_694 ec85815_4452_1_718) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1539 P m t D (ec85815_4452_1_865 P)

omit hf hc in
theorem ec85815_4452_1_1545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 26214399)) ec85815_4452_1_983) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_983 Bool.false (nat_lit 26214399) (ec85815_4452_1_1540 P m t D)

omit hf hc in
theorem ec85815_4452_1_1549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_912 ec85815_4452_1_1081) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1277 P m t D ec85815_4452_1_912 ec85815_4452_1_1081 Bool.false Bool.false (ec85815_4452_1_1275 P m t D ec85815_4452_1_891 Bool.false (nat_lit 65535) (ec85815_4452_1_1278 P m t D (ec85815_4452_1_11 D) (ec85815_4452_1_530 D) ec85815_4452_1_671 ec85815_4452_1_504 (ec85815_4452_1_1279 P m t D D ec85815_4452_1_644 (nat_lit 2) (ec85815_4452_1_1272 P m t D ec85815_4452_1_396 D (ec85815_4452_1_1204 P m t D) (ec85815_4452_1_1390 P m t D))) (ec85815_4452_1_1271 P m t D ec85815_4452_1_3 (ec85815_4452_1_530 D) ec85815_4452_1_297 (ec85815_4452_1_1423 P m t D)) (ec85815_4452_1_843 D))) (ec85815_4452_1_1275 P m t D ec85815_4452_1_1068 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4452_1_1273 P m t D) (ec85815_4452_1_734 m t) (ec85815_4452_1_661 m t) ec85815_4452_1_532 ec85815_4452_1_972 (ec85815_4452_1_1272 P m t D ec85815_4452_1_74 (ec85815_4452_1_734 m t) (ec85815_4452_1_719 D) (ec85815_4452_1_1418 P m t D)) (ec85815_4452_1_1274 P m t D (ec85815_4452_1_569 m) (ec85815_4452_1_207 t) ec85815_4452_1_692 ec85815_4452_1_673 (ec85815_4452_1_1271 P m t D ec85815_4452_1_418 (ec85815_4452_1_569 m) (ec85815_4452_1_1229 P m t D) (ec85815_4452_1_1269 P m t D)) (ec85815_4452_1_1271 P m t D ec85815_4452_1_411 (ec85815_4452_1_207 t) (ec85815_4452_1_1218 P m t D) (ec85815_4452_1_1355 P m t D))) (ec85815_4452_1_660 m t)))

omit hf hc in
theorem ec85815_4452_1_1555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_594 m) ec85815_4452_1_479) (Nat.add ec85815_4452_1_697 ec85815_4452_1_648) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1323 P m t D (ec85815_4452_1_594 m) ec85815_4452_1_479 ec85815_4452_1_697 ec85815_4452_1_648 (ec85815_4452_1_1321 P m t D ec85815_4452_1_293 (ec85815_4452_1_594 m) (ec85815_4452_1_1048 P) (ec85815_4452_1_1435 P m t D)) (ec85815_4452_1_1459 P m t D)

omit hf hc in
theorem ec85815_4452_1_1556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) ec85815_4452_1_1187 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_1161 ec85815_4452_1_1187) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1277 P m t D ec85815_4452_1_1161 ec85815_4452_1_1187 Bool.false Bool.true (ec85815_4452_1_1549 P m t D)

omit hf hc in
theorem ec85815_4452_1_1568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_566 ec85815_4452_1_855) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1291 P m t D ec85815_4452_1_566 ec85815_4452_1_855 Bool.true Bool.true (ec85815_4452_1_1295 P m t D ec85815_4452_1_524 Bool.true (nat_lit 181700429126039083417529) (ec85815_4452_1_1293 P m t D OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 (nat_lit 0) ec85815_4452_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1289 P m t D)) (ec85815_4452_1_1432 P m t D) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec85815_4452_1_1509 P m t D)

omit hf hc in
theorem ec85815_4452_1_1574 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (ec85815_4452_1_763 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_594 m) ec85815_4452_1_479) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_802 ec85815_4452_1_957) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1326 P m t D (ec85815_4452_1_763 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_594 m) ec85815_4452_1_479) ec85815_4452_1_802 ec85815_4452_1_957 (ec85815_4452_1_1318 P m t D ec85815_4452_1_496 (ec85815_4452_1_763 m t) (ec85815_4452_1_1284 P m t D) (ec85815_4452_1_1388 P m t D)) (ec85815_4452_1_1555 P m t D)

omit hf hc in
theorem ec85815_4452_1_1575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @Eq.{1} Real ec85815_4452_1_415 ec85815_4452_1_193 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_612 ec85815_4452_1_599) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1465 P m t D (ec85815_4452_1_1476 P m t D)

omit hf hc in
theorem ec85815_4452_1_1576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_612 ec85815_4452_1_599) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1575 P m t D ec85815_4452_1_576

omit hf hc in
theorem ec85815_4452_1_1580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_974 ec85815_4452_1_1147) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1291 P m t D ec85815_4452_1_974 ec85815_4452_1_1147 Bool.false Bool.false (ec85815_4452_1_1295 P m t D ec85815_4452_1_959 Bool.false (nat_lit 99) (ec85815_4452_1_1294 P m t D (ec85815_4452_1_49 P) (ec85815_4452_1_539 P) ec85815_4452_1_663 ec85815_4452_1_672 (ec85815_4452_1_1290 P m t D (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_656 (nat_lit 100) (ec85815_4452_1_1288 P m t D ec85815_4452_1_361 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1156 P m t D) (ec85815_4452_1_1402 P m t D))) (ec85815_4452_1_1287 P m t D ec85815_4452_1_382 (ec85815_4452_1_539 P) (ec85815_4452_1_1173 P m t D) (ec85815_4452_1_1395 P m t D)) (ec85815_4452_1_865 P))) (ec85815_4452_1_1518 P m t D)

omit hf hc in
theorem ec85815_4452_1_1585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 299)) ec85815_4452_1_906) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_906 Bool.false (nat_lit 299) (ec85815_4452_1_1576 P m t D)

omit hf hc in
theorem ec85815_4452_1_1587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) ec85815_4452_1_1217 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_1214 ec85815_4452_1_1217) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1291 P m t D ec85815_4452_1_1214 ec85815_4452_1_1217 Bool.false Bool.true (ec85815_4452_1_1580 P m t D)

omit hf hc in
theorem ec85815_4452_1_1588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_995 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_918 ec85815_4452_1_995) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_918 ec85815_4452_1_995 Bool.false Bool.false (ec85815_4452_1_1585 P m t D)

omit hf hc in
theorem ec85815_4452_1_1595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_589 ec85815_4452_1_797) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1534 P m t D ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_4452_1_734 m t)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_734 m t) (ec85815_4452_1_1439 m t)))

omit hf hc in
theorem ec85815_4452_1_1599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) ec85815_4452_1_1095 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_985 ec85815_4452_1_1095) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1277 P m t D ec85815_4452_1_985 ec85815_4452_1_1095 Bool.true Bool.true (ec85815_4452_1_1595 P m t D)

omit hf hc in
theorem ec85815_4452_1_1615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_964 ec85815_4452_1_1000) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1291 P m t D ec85815_4452_1_964 ec85815_4452_1_1000 Bool.false Bool.true (ec85815_4452_1_1295 P m t D ec85815_4452_1_949 Bool.false (nat_lit 49) (ec85815_4452_1_1297 P m t D (ec85815_4452_1_97 m) (ec85815_4452_1_572 P) ec85815_4452_1_609 ec85815_4452_1_711 (ec85815_4452_1_1288 P m t D ec85815_4452_1_216 (ec85815_4452_1_97 m) (ec85815_4452_1_1094 m t D) (ec85815_4452_1_1412 P m t D)) (ec85815_4452_1_1287 P m t D ec85815_4452_1_430 (ec85815_4452_1_572 P) (ec85815_4452_1_1219 P m t D) (ec85815_4452_1_1358 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec85815_4452_1_57 m) (ec85815_4452_1_545 P) (@And.right (@LT.lt.{0} Nat instLTNat ec85815_4452_1_68 ν) (@LE.le.{0} Real Real.instLE (ec85815_4452_1_57 m) (ec85815_4452_1_545 P)) (@And.right (@LT.lt.{0} Nat instLTNat ec85815_4452_1_68 m) (And (@LT.lt.{0} Nat instLTNat ec85815_4452_1_68 ν) (@LE.le.{0} Real Real.instLE (ec85815_4452_1_57 m) (ec85815_4452_1_545 P))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.size P C f m ν hf hc))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_542 P) (ec85815_4452_1_572 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec85815_4452_1_71 (ec85815_4452_1_687 P) (Nat.add ec85815_4452_1_336 ec85815_4452_1_425) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_542 P) (nat_lit 0) (ec85815_4452_1_113 ec85815_4452_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_761 P)) (ec85815_4452_1_760 P ec85815_4452_1_27 (ec85815_4452_1_542 P) (ec85815_4452_1_156 P) (ec85815_4452_1_752 P)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_761 P) ec85815_4452_1_336 ec85815_4452_1_425 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_761 P) ec85815_4452_1_264 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_761 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec85815_4452_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_761 P)) (ec85815_4452_1_750 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec85815_4452_1_1097 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_4452_1_26 P) ec85815_4452_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1 (ec85815_4452_1_48 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_761 P) (ec85815_4452_1_58 P) (ec85815_4452_1_542 P) ec85815_4452_1_240 ec85815_4452_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_761 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_159 (nat_lit 3) (ec85815_4452_1_760 P (nat_lit 1) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec85815_4452_1_1097 P))) (ec85815_4452_1_750 P ec85815_4452_1_27 (ec85815_4452_1_542 P) (ec85815_4452_1_156 P) (ec85815_4452_1_752 P)) (ec85815_4452_1_871 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec85815_4452_1_572 P) (ec85815_4452_1_542 P) (ec85815_4452_1_562 P)))))) (ec85815_4452_1_1568 P m t D)

omit hf hc in
theorem ec85815_4452_1_1616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) ec85815_4452_1_1194 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_1150 ec85815_4452_1_1194) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1291 P m t D ec85815_4452_1_1150 ec85815_4452_1_1194 Bool.true Bool.true (ec85815_4452_1_1615 P C f m ν hf hc t D)

omit hf hc in
theorem ec85815_4452_1_1653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_918 ec85815_4452_1_995) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1588 P m t D (ec85815_4452_1_1545 P m t D)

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
theorem ec27420_3653_1_81 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec27420_3653_1_77 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec27420_3653_1_77 P))) (ec27420_3653_1_77 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27420_3653_1_77 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_97 :
    Nat :=
  ec27420_3653_1_94 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_103 :
    Nat :=
  Nat.mul (nat_lit 69) ec27420_3653_1_97

omit hy in
@[reducible] noncomputable def ec27420_3653_1_125 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_39

omit hy in
@[reducible] noncomputable def ec27420_3653_1_138 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_52

omit hy in
@[reducible] noncomputable def ec27420_3653_1_143 :
    Nat :=
  Nat.mul (nat_lit 300) ec27420_3653_1_138

omit hy in
@[reducible] noncomputable def ec27420_3653_1_144 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_66

omit hy in
@[reducible] noncomputable def ec27420_3653_1_147 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_70

omit hy in
@[reducible] noncomputable def ec27420_3653_1_151 :
    Nat :=
  ec27420_3653_1_94 ec27420_3653_1_72

omit hy in
@[reducible] noncomputable def ec27420_3653_1_184 :
    Nat :=
  Nat.add ec27420_3653_1_144 ec27420_3653_1_147

omit hy in
theorem ec27420_3653_1_238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec27420_3653_1_230 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


