-- Prove2me | Definitions.hex_92.hex_c6.Def_OAIQ844VE499
-- name    : OAIQ844VE499
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:05:58.646512+00:00
-- url     : https://prove2.me/theorems/92c6610f-866b-51d5-be83-b3c24352505a
-- title:
--   Definitions bundle OAIQ844VE499 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 138 declarations of OpenAI's Lean: 37 definitions and 101 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_252`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_258`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_263`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_268`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_269`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_273`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_276`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_281`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_294`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_300`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_313`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_325`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_329`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_340`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_346`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_357`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_364`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_402`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_436`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_443`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_461`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_464`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_472`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_484`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_487`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_504`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_506`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_512`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_591`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_608`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_620`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE490`, `OAIQ844VE491`, `OAIQ844VE492` and `OAIQ844VE493` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE503`, `OAIQ844VE504`, `OAIQ844VE505`, `OAIQ844VE506`, `OAIQ844VE507` and `OAIQ844VE508`.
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
import Definitions.hex_b6.hex_8b.Def_OAIQ844VE490
import Definitions.hex_0d.hex_cc.Def_OAIQ844VE491
import Definitions.hex_9b.hex_c0.Def_OAIQ844VE492
import Definitions.hex_98.hex_85.Def_OAIQ844VE493

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_4452_1_1407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_477 ec85815_4452_1_361) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1287 P m t D ec85815_4452_1_361 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1156 P m t D) (ec85815_4452_1_1402 P m t D)

omit hf hc in
theorem ec85815_4452_1_1443 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_556 ec85815_4452_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1318 P m t D ec85815_4452_1_82 ec85815_4452_1_455 ec85815_4452_1_627 (ec85815_4452_1_1440 P m t D)

omit hf hc in
theorem ec85815_4452_1_1447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_666 → @LE.le.{0} Real Real.instLE (ec85815_4452_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_643 ec85815_4452_1_666) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1326 P m t D (ec85815_4452_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_643 ec85815_4452_1_666 (ec85815_4452_1_1318 P m t D ec85815_4452_1_136 (ec85815_4452_1_443 P) ec85815_4452_1_884 (ec85815_4452_1_1438 P m t D))

omit hf hc in
theorem ec85815_4452_1_1457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) ec85815_4452_1_415 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_556 ec85815_4452_1_19) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1321 P m t D ec85815_4452_1_19 ec85815_4452_1_415 ec85815_4452_1_326 (ec85815_4452_1_1442 P m t D)

omit hf hc in
theorem ec85815_4452_1_1458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4452_1_455)) (Nat.mul (nat_lit 100) ec85815_4452_1_626) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1324 P m t D ec85815_4452_1_455 ec85815_4452_1_626 (nat_lit 100) (ec85815_4452_1_1443 P m t D)

omit hf hc in
theorem ec85815_4452_1_1464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667974379114800) ec85815_4452_1_556 (ec85815_4452_1_1312 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_556 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1318 P m t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131138340667974379114800)) (ec85815_4452_1_1456 P m t D)

omit hf hc in
theorem ec85815_4452_1_1466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (ec85815_4452_1_57 m) ec85815_4452_1_779 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_415 (ec85815_4452_1_57 m)) (Nat.add ec85815_4452_1_613 ec85815_4452_1_779) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1323 P m t D ec85815_4452_1_415 (ec85815_4452_1_57 m) ec85815_4452_1_613 ec85815_4452_1_779 (ec85815_4452_1_1457 P m t D)

omit hf hc in
theorem ec85815_4452_1_1467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) ec85815_4452_1_200 ec85815_4452_1_615 → @LT.lt.{0} Real Real.instLT ec85815_4452_1_474 ec85815_4452_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_650 ec85815_4452_1_615) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1322 P m t D ec85815_4452_1_474 ec85815_4452_1_200 ec85815_4452_1_650 ec85815_4452_1_615 (ec85815_4452_1_1458 P m t D)

omit hf hc in
theorem ec85815_4452_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_4452_1_111) (Nat.mul (nat_lit 1048576) ec85815_4452_1_571) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1337 P m t D (nat_lit 1048576) (ec85815_4452_1_1463 P m t D)

omit hf hc in
theorem ec85815_4452_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec85815_4452_1_111)) (Nat.mul (nat_lit 18446744073709551616) ec85815_4452_1_590) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1324 P m t D ec85815_4452_1_111 ec85815_4452_1_590 (nat_lit 18446744073709551616) (ec85815_4452_1_1464 P m t D)

omit hf hc in
theorem ec85815_4452_1_1487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add (nat_lit 0) ec85815_4452_1_571) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1322 P m t D OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 (nat_lit 0) ec85815_4452_1_571 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1317 P m t D)) (ec85815_4452_1_1463 P m t D)

omit hf hc in
theorem ec85815_4452_1_1488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add (nat_lit 0) ec85815_4452_1_571) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1487 P m t D OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_4452_1_1490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (ec85815_4452_1_443 P) ec85815_4452_1_652 → @LT.lt.{0} Real Real.instLT ec85815_4452_1_208 (ec85815_4452_1_443 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_603 ec85815_4452_1_652) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1322 P m t D ec85815_4452_1_208 (ec85815_4452_1_443 P) ec85815_4452_1_603 ec85815_4452_1_652 (ec85815_4452_1_1478 P m t D)

omit hf hc in
theorem ec85815_4452_1_1492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_734 m t) (ec85815_4452_1_661 m t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_798 ec85815_4452_1_1047) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1328 P m t D (ec85815_4452_1_734 m t) (ec85815_4452_1_661 m t) ec85815_4452_1_798 ec85815_4452_1_1047 (ec85815_4452_1_1318 P m t D ec85815_4452_1_471 (ec85815_4452_1_734 m t) (ec85815_4452_1_1253 P m t D) (ec85815_4452_1_1398 P m t D)) (ec85815_4452_1_1336 P m t D (ec85815_4452_1_207 t) ec85815_4452_1_826 ec85815_4452_1_748 (ec85815_4452_1_1387 P m t D) (ec85815_4452_1_1321 P m t D ec85815_4452_1_401 (ec85815_4452_1_207 t) (ec85815_4452_1_1182 P m D) (ec85815_4452_1_1425 P m t D)))

omit hf hc in
theorem ec85815_4452_1_1493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_798 ec85815_4452_1_1047) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1492 P m t D (ec85815_4452_1_660 m t)

omit hf hc in
theorem ec85815_4452_1_1498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 48357032784585166988028149159)) ec85815_4452_1_614) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_614 Bool.true (nat_lit 48357032784585166988028149159) (ec85815_4452_1_1488 P m t D)

omit hf hc in
theorem ec85815_4452_1_1503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 99)) ec85815_4452_1_1129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_1129 Bool.false (nat_lit 99) (ec85815_4452_1_1493 P m t D)

omit hf hc in
theorem ec85815_4452_1_1510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_1125 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_641 ec85815_4452_1_1125) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_641 ec85815_4452_1_1125 Bool.true Bool.true (ec85815_4452_1_1498 P m t D)

omit hf hc in
theorem ec85815_4452_1_1511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_952 ec85815_4452_1_543) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D)) ↦ ec85815_4452_1_1248 P m t D ec85815_4452_1_952 ec85815_4452_1_543 Bool.false Bool.true (ec85815_4452_1_1246 P m t D ec85815_4452_1_942 Bool.false (nat_lit 49) (ec85815_4452_1_1250 P m t D (ec85815_4452_1_277 t) (ec85815_4452_1_55 D) ec85815_4452_1_629 ec85815_4452_1_668 (ec85815_4452_1_1245 P m t D ec85815_4452_1_357 (ec85815_4452_1_277 t) (ec85815_4452_1_1151 P m t D) (ec85815_4452_1_1392 P m t D)) (ec85815_4452_1_1243 P m t D ec85815_4452_1_402 (ec85815_4452_1_55 D) (ec85815_4452_1_1206 P m t D) (ec85815_4452_1_1350 P m t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec85815_4452_1_207 t) (Real.exp D) ht (ec85815_4452_1_125 t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_55 D) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero D (ec85815_4452_1_55 D) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_539 P) D (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec85815_4452_1_70 (ec85815_4452_1_682 P) (Nat.add ec85815_4452_1_335 ec85815_4452_1_419) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_539 P) (nat_lit 0) ec85815_4452_1_259 (ec85815_4452_1_766 P) (ec85815_4452_1_1098 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_4452_1_770 P ec85815_4452_1_335 ec85815_4452_1_419 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_758 P) ec85815_4452_1_241 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_758 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec85815_4452_1_144 (ec85815_4452_1_772 P) (ec85815_4452_1_1165 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1366 P) (ec85815_4452_1_48 P)))) (ec85815_4452_1_1316 P))) h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec85815_4452_1_55 D) D (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false D).2)))))) (ec85815_4452_1_1246 P m t D ec85815_4452_1_498 Bool.true (nat_lit 92233720368547758079929) (ec85815_4452_1_1247 P m t D OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 (nat_lit 0) ec85815_4452_1_472 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1241 P m t D)) (ec85815_4452_1_1424 P m t D) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hf hc in
theorem ec85815_4452_1_1513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_569 m) ec85815_4452_1_202) (Nat.add ec85815_4452_1_826 ec85815_4452_1_616) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1336 P m t D ec85815_4452_1_202 ec85815_4452_1_826 ec85815_4452_1_616 (ec85815_4452_1_1387 P m t D) (ec85815_4452_1_1477 P m t D)

omit hf hc in
theorem ec85815_4452_1_1514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_1111 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1134 ec85815_4452_1_1111) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_1134 ec85815_4452_1_1111 Bool.false Bool.false (ec85815_4452_1_1503 P m t D)

omit hf hc in
theorem ec85815_4452_1_1517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) ec85815_4452_1_1179 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_1052 ec85815_4452_1_1179) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D)) ↦ ec85815_4452_1_1248 P m t D ec85815_4452_1_1052 ec85815_4452_1_1179 Bool.true Bool.true (ec85815_4452_1_1511 P m t D h ht)

omit hf hc in
theorem ec85815_4452_1_1531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_415 (ec85815_4452_1_57 m)) (Nat.add ec85815_4452_1_613 ec85815_4452_1_779) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1466 P m t D (ec85815_4452_1_1321 P m t D ec85815_4452_1_423 (ec85815_4452_1_57 m) (ec85815_4452_1_1201 P m t D) (ec85815_4452_1_1415 P m t D))

omit hf hc in
theorem ec85815_4452_1_1550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_569 m) (ec85815_4452_1_490 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_821 ec85815_4452_1_979) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1328 P m t D (ec85815_4452_1_569 m) (ec85815_4452_1_490 m) ec85815_4452_1_821 ec85815_4452_1_979 (ec85815_4452_1_1318 P m t D ec85815_4452_1_527 (ec85815_4452_1_569 m) (ec85815_4452_1_1307 P m t D) (ec85815_4452_1_1319 P m t D)) (ec85815_4452_1_1531 P m t D)

omit hf hc in
theorem ec85815_4452_1_1551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_821 ec85815_4452_1_979) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1550 P m t D (ec85815_4452_1_489 m)

omit hf hc in
theorem ec85815_4452_1_1553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (ec85815_4452_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_643 ec85815_4452_1_666) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1447 P m t D (ec85815_4452_1_1321 P m t D ec85815_4452_1_224 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1008 P) (ec85815_4452_1_1436 P m t D))

omit hf hc in
theorem ec85815_4452_1_1554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_643 ec85815_4452_1_666) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1553 P m t D (ec85815_4452_1_48 P)

omit hf hc in
theorem ec85815_4452_1_1557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 2621439999)) ec85815_4452_1_948) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_948 Bool.false (nat_lit 2621439999) (ec85815_4452_1_1554 P m t D)

omit hf hc in
theorem ec85815_4452_1_1558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 299)) ec85815_4452_1_1109) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_1109 Bool.false (nat_lit 299) (ec85815_4452_1_1551 P m t D)

omit hf hc in
theorem ec85815_4452_1_1569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT ec85815_4452_1_208 (ec85815_4452_1_443 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_603 ec85815_4452_1_652) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1490 P m t D (ec85815_4452_1_1321 P m t D ec85815_4452_1_136 (ec85815_4452_1_443 P) ec85815_4452_1_884 (ec85815_4452_1_1438 P m t D))

omit hf hc in
theorem ec85815_4452_1_1581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4452_1_594 m)) (ec85815_4452_1_578 m ec85815_4452_1_202) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_712 ec85815_4452_1_1004) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1322 P m t D (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_4452_1_594 m)) (ec85815_4452_1_578 m ec85815_4452_1_202) ec85815_4452_1_712 ec85815_4452_1_1004 (ec85815_4452_1_1324 P m t D (ec85815_4452_1_594 m) ec85815_4452_1_700 (nat_lit 65536) (ec85815_4452_1_1318 P m t D ec85815_4452_1_293 (ec85815_4452_1_594 m) (ec85815_4452_1_1048 P) (ec85815_4452_1_1435 P m t D))) (ec85815_4452_1_1513 P m t D)

omit hf hc in
theorem ec85815_4452_1_1601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_712 ec85815_4452_1_1004) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1581 P m t D ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_4452_1_569 m)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_569 m) (ec85815_4452_1_1414 m)))

omit hf hc in
theorem ec85815_4452_1_1603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 199)) ec85815_4452_1_1102) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_1102 Bool.true (nat_lit 199) (ec85815_4452_1_1601 P m t D)

omit hf hc in
theorem ec85815_4452_1_1607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_939 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1106 ec85815_4452_1_939) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_1106 ec85815_4452_1_939 Bool.true Bool.true (ec85815_4452_1_1603 P m t D)

omit hf hc in
theorem ec85815_4452_1_1626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1134 ec85815_4452_1_1111) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1514 P m t D (ec85815_4452_1_1558 P m t D)

omit hf hc in
theorem ec85815_4452_1_1632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_1052 ec85815_4452_1_1179) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D)) ↦ ec85815_4452_1_1517 P m t D h ht (ec85815_4452_1_1571 P m t D h)

omit hf hc in
theorem ec85815_4452_1_1638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) ec85815_4452_1_1268 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_1256 ec85815_4452_1_1268) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D)) ↦ ec85815_4452_1_1248 P m t D ec85815_4452_1_1256 ec85815_4452_1_1268 Bool.true Bool.true (ec85815_4452_1_1632 P m t D h ht)

omit hf hc in
theorem ec85815_4452_1_1825 :
    ∀ (m : Nat) (t : Int), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_734 m t) :=
  fun (m : Nat) (t : Int) ↦ ec85815_4452_1_1439 m t

omit hf hc in
theorem ec85815_4452_1_1829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) ec85815_4452_1_396 (ec85815_4452_1_1204 P m t D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1394 P m t D

omit hf hc in
theorem ec85815_4452_1_1830 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D)) (ec85815_4452_1_734 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_456 ec85815_4452_1_74) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1422 P m t D

omit hf hc in
theorem ec85815_4452_1_1844 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_477 ec85815_4452_1_361) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1407 P m t D

omit hf hc in
theorem ec85815_4452_1_1871 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D

omit hf hc in
theorem ec85815_4452_1_1872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add k l) (Bool.or s t_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D

omit hf hc in
theorem ec85815_4452_1_1874 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_1015 m ν t) (ec85815_4452_1_907 P C f D)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_1859 m ν t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_1015 m ν t) (ec85815_4452_1_907 P C f D))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_1865 P C f D) (ec85815_4452_1_1859 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4004) ec85815_4452_1_69 (ec85815_4452_1_1084 P C f D) (Nat.add ec85815_4452_1_376 ec85815_4452_1_426) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_1865 P C f D) (nat_lit 0) ec85815_4452_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_1866 P C f D)) (ec85815_4452_1_1867 P C f D (nat_lit 1) (ec85815_4452_1_1865 P C f D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec85815_4452_1_1869 P C f D)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_1866 P C f D) ec85815_4452_1_376 ec85815_4452_1_426 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_1866 P C f D) ec85815_4452_1_310 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_1866 P C f D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_1868 P C f D) (nat_lit 0) ec85815_4452_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1866 P C f D)) (ec85815_4452_1_1863 P C f D ec85815_4452_1_43 (ec85815_4452_1_1868 P C f D) (ec85815_4452_1_1870 P C f D) (ec85815_4452_1_1864 P C f D)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4452_1_1858 P C D) (ec85815_4452_1_453 f)).2.2.2.2.1 ((ec85815_4452_1_184 P C D).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec85815_4452_1_33 P C)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero D (ec85815_4452_1_1409 P D h))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_453 f) (ec85815_4452_1_1158 P f hf))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_1866 P C f D) (ec85815_4452_1_1861 P C f D) (ec85815_4452_1_1865 P C f D) ec85815_4452_1_304 ec85815_4452_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_1866 P C f D) (ec85815_4452_1_1868 P C f D) ec85815_4452_1_219 (nat_lit 1000) (ec85815_4452_1_1867 P C f D ec85815_4452_1_43 (ec85815_4452_1_1868 P C f D) (ec85815_4452_1_1870 P C f D) (ec85815_4452_1_1864 P C f D))) (ec85815_4452_1_1863 P C f D (nat_lit 1) (ec85815_4452_1_1865 P C f D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec85815_4452_1_1869 P C f D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec85815_4452_1_1858 P C D) (ec85815_4452_1_755 f) (ec85815_4452_1_468 f) (ec85815_4452_1_1865 P C f D) (ec85815_4452_1_1861 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec85815_4452_1_448 P C D (ec85815_4452_1_755 f)) (ec85815_4452_1_1865 P C f D) (ec85815_4452_1_1862 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_4452_1_1858 P C D) (ec85815_4452_1_755 f) (ec85815_4452_1_1857 P C D) (ec85815_4452_1_863 f) (ec85815_4452_1_1862 P C f D) (ec85815_4452_1_135 P C D (ec85815_4452_1_427 P C) (ec85815_4452_1_375 D) (ec85815_4452_1_1857 P C D) (ec85815_4452_1_163 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single D) (ec85815_4452_1_346 P C (ec85815_4452_1_375 D) (ec85815_4452_1_375 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec85815_4452_1_375 D)))) (ec85815_4452_1_768 f) (ec85815_4452_1_1852 P C (ec85815_4452_1_375 D) (ec85815_4452_1_863 f) (ec85815_4452_1_1854 f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL D ec85815_4452_1_111 (ec85815_4452_1_863 f) (ec85815_4452_1_863 f) (ec85815_4452_1_867 f)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec85815_4452_1_854 P C f) D (ec85815_4452_1_935 P C f) (ec85815_4452_1_375 D) (ec85815_4452_1_1862 P C f D) (ec85815_4452_1_1306 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single D) (ec85815_4452_1_1852 P C (ec85815_4452_1_863 f) (ec85815_4452_1_375 D) (ec85815_4452_1_1854 f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR D (ec85815_4452_1_863 f) ec85815_4452_1_111 (ec85815_4452_1_863 f) (ec85815_4452_1_870 f))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec85815_4452_1_1858 P C D) (nat_lit 1000) (ec85815_4452_1_453 f) (ec85815_4452_1_1868 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec85815_4452_1_1868 P C f D))) (ec85815_4452_1_1083 f))))) (ec85815_4452_1_1873 P C f m ν t D h_1)

omit hf hc in
theorem ec85815_4452_1_1875 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_1015 m ν t) (ec85815_4452_1_907 P C f D)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_1853 m t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_1015 m ν t) (ec85815_4452_1_907 P C f D))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_4452_1_1853 m t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4452_1_1853 m t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_4452_1_1859 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec85815_4452_1_1006 m ν t).1 ((ec85815_4452_1_1856 m ν).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec85815_4452_1_76 (ec85815_4452_1_732 m) ec85815_4452_1_591 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_567 m) (nat_lit 0) ec85815_4452_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_788 m)) (ec85815_4452_1_792 m ec85815_4452_1_37 (ec85815_4452_1_567 m) (ec85815_4452_1_213 m) (ec85815_4452_1_789 m)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_788 m) ec85815_4452_1_333 ec85815_4452_1_422 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_788 m) ec85815_4452_1_275 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_788 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_57 m) (nat_lit 0) ec85815_4452_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_788 m)) (ec85815_4452_1_787 m (nat_lit 1) (ec85815_4452_1_57 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_4452_1_1110 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules m).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_788 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4452_1_57 m)) (ec85815_4452_1_567 m) ec85815_4452_1_274 ec85815_4452_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4452_1_788 m) (ec85815_4452_1_57 m) ec85815_4452_1_165 (nat_lit 10) (ec85815_4452_1_792 m (nat_lit 1) (ec85815_4452_1_57 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec85815_4452_1_1110 m))) (ec85815_4452_1_787 m ec85815_4452_1_37 (ec85815_4452_1_567 m) (ec85815_4452_1_213 m) (ec85815_4452_1_789 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_4452_1_567 m) (ec85815_4452_1_57 m) Bool.false (nat_lit 10) (nat_lit 0) (ec85815_4452_1_560 m))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules ν).1)) (ec85815_4452_1_1874 P C f m ν hf t D h h_1))

omit hf hc in
theorem ec85815_4825_1_219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4825_1_217 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_4825_1_217 P))) (ec85815_4825_1_217 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_4825_1_217 P)

omit hf hc in
theorem ec85815_4825_1_222 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_4825_1_217 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_4825_1_219 P).1

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_258 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_262 :
    Nat :=
  ec85815_4825_1_258 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_263 :
    Nat :=
  ec85815_4825_1_252 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_268 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_4825_1_263

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_269 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_4825_1_262

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_273 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_36

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_276 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 176076987873439743)) ec85815_4825_1_269

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_281 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_4825_1_273

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_294 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_90

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_298 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_112

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_300 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_112

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_313 :
    Nat :=
  Nat.mul (nat_lit 10000) ec85815_4825_1_298

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_325 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_121

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_329 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_129

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_340 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_148

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_346 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_357 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_4825_1_346

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_364 :
    Nat :=
  ec85815_4825_1_252 ec85815_4825_1_199

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_402 :
    Nat :=
  ec85815_4825_1_258 ec85815_4825_1_242

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_436 :
    Nat :=
  Nat.add ec85815_4825_1_268 ec85815_4825_1_281

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_443 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2561779828223999)) ec85815_4825_1_436

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_461 :
    Nat :=
  Nat.add ec85815_4825_1_294 ec85815_4825_1_300

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_464 :
    Nat :=
  ec85815_4825_1_17 ec85815_4825_1_461

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_472 :
    Nat :=
  Nat.add ec85815_4825_1_325 ec85815_4825_1_329

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_484 :
    Nat :=
  Nat.add ec85815_4825_1_357 ec85815_4825_1_340

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_487 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 42863767060479)) ec85815_4825_1_484

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_504 :
    Nat :=
  Nat.add ec85815_4825_1_276 ec85815_4825_1_443

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_506 :
    Nat :=
  Nat.add ec85815_4825_1_364 ec85815_4825_1_402

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_512 :
    Nat :=
  ec85815_4825_1_10 ec85815_4825_1_506

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_591 :
    Nat :=
  Nat.add ec85815_4825_1_472 ec85815_4825_1_487

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_608 :
    Nat :=
  Nat.add ec85815_4825_1_512 ec85815_4825_1_504

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_620 :
    Nat :=
  Nat.add ec85815_4825_1_464 ec85815_4825_1_591

omit hf hc in
theorem ec85815_4825_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)

omit hf hc in
theorem ec85815_4825_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)

omit hf hc in
theorem ec85815_4825_1_666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_249 (ec85815_4825_1_661 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)

omit hf hc in
theorem ec85815_4825_1_667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2606355472304291448) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2606355472304291448) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2606355472304291448) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)

omit hf hc in
theorem ec85815_4825_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_4825_1_668 P f)

omit hf hc in
theorem ec85815_4825_1_671 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4825_1_668 P f)

omit hf hc in
theorem ec85815_4825_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4825_1_668 P f)

omit hf hc in
theorem ec85815_4825_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4825_1_668 P f)

omit hf hc in
theorem ec85815_4825_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_4825_1_668 P f)

omit hf hc in
theorem ec85815_4825_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4825_1_668 P f)

omit hf hc in
theorem ec85815_4825_1_720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_245 (ec85815_4825_1_657 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_245 (ec85815_4825_1_67 P) (ec85815_4825_1_657 P f) (ec85815_4825_1_666 P f)

omit hf hc in
theorem ec85815_4825_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_243 (ec85815_4825_1_653 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_243 ec85815_4825_1_181 (ec85815_4825_1_653 P f) (ec85815_4825_1_720 P f)

omit hf hc in
theorem ec85815_4825_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_242 (ec85815_4825_1_651 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_242 (ec85815_4825_1_14 f) (ec85815_4825_1_651 P f) (ec85815_4825_1_727 P f)

omit hf hc in
theorem ec85815_4825_1_730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_233 (ec85815_4825_1_646 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_233 (ec85815_4825_1_43 P) (ec85815_4825_1_646 P f) (ec85815_4825_1_728 P f)

omit hf hc in
theorem ec85815_4825_1_732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_232 (ec85815_4825_1_644 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_232 (ec85815_4825_1_29 P) (ec85815_4825_1_644 P f) (ec85815_4825_1_730 P f)

omit hf hc in
theorem ec85815_4825_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_224 (ec85815_4825_1_642 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_224 (ec85815_4825_1_139 f) (ec85815_4825_1_642 P f) (ec85815_4825_1_732 P f)

omit hf hc in
theorem ec85815_4825_1_754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_214 (ec85815_4825_1_634 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_214 (ec85815_4825_1_197 P f) (ec85815_4825_1_634 P f) (ec85815_4825_1_744 P f)

omit hf hc in
theorem ec85815_4825_1_757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_209 (ec85815_4825_1_631 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_209 (ec85815_4825_1_220 P) (ec85815_4825_1_631 P f) (ec85815_4825_1_754 P f)

omit hf hc in
theorem ec85815_4825_1_767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_199 (ec85815_4825_1_622 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_199 (ec85815_4825_1_228 P) (ec85815_4825_1_622 P f) (ec85815_4825_1_757 P f)

omit hf hc in
theorem ec85815_4825_1_773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_187 (ec85815_4825_1_617 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_187 (ec85815_4825_1_191 P) (ec85815_4825_1_617 P f) (ec85815_4825_1_767 P f)

omit hf hc in
theorem ec85815_4825_1_783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_171 (ec85815_4825_1_603 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_171 (ec85815_4825_1_207 P) (ec85815_4825_1_603 P f) (ec85815_4825_1_773 P f)

omit hf hc in
theorem ec85815_4825_1_788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_163 (ec85815_4825_1_595 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_163 (ec85815_4825_1_48 P) (ec85815_4825_1_595 P f) (ec85815_4825_1_783 P f)

omit hf hc in
theorem ec85815_4825_1_799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_148 (ec85815_4825_1_563 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_148 (ec85815_4825_1_156 P) (ec85815_4825_1_563 P f) (ec85815_4825_1_788 P f)

omit hf hc in
theorem ec85815_4825_1_805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_129 (ec85815_4825_1_542 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_129 (ec85815_4825_1_192 P) (ec85815_4825_1_542 P f) (ec85815_4825_1_799 P f)

omit hf hc in
theorem ec85815_4825_1_815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_121 (ec85815_4825_1_488 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_121 (ec85815_4825_1_186 P f) (ec85815_4825_1_488 P) (ec85815_4825_1_805 P f)

omit hf hc in
theorem ec85815_4825_1_821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_115 (ec85815_4825_1_466 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_115 ec85815_4825_1_32 (ec85815_4825_1_466 P) (ec85815_4825_1_815 P f)

omit hf hc in
theorem ec85815_4825_1_838 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_112 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4825_1_442 P) (ec85815_4825_1_821 P f)

omit hf hc in
theorem ec85815_4825_1_839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_112 (ec85815_4825_1_442 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_112 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4825_1_442 P) (ec85815_4825_1_821 P f)

omit hf hc in
theorem ec85815_4825_1_847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_90 ec85815_4825_1_362 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_90 (ec85815_4825_1_141 P) ec85815_4825_1_362 (ec85815_4825_1_839 P f)

omit hf hc in
theorem ec85815_4825_1_848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4825_1_141 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 ec85815_4825_1_90) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f ec85815_4825_1_90 (ec85815_4825_1_141 P) ec85815_4825_1_362 (ec85815_4825_1_839 P f)

omit hf hc in
theorem ec85815_4825_1_857 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_83 ec85815_4825_1_303 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_83 ec85815_4825_1_31 ec85815_4825_1_303 (ec85815_4825_1_847 P f)

omit hf hc in
theorem ec85815_4825_1_866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4825_1_300 → @LE.le.{0} Real Real.instLE (ec85815_4825_1_141 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_294 ec85815_4825_1_300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_675 P f (ec85815_4825_1_141 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4825_1_294 ec85815_4825_1_300 (ec85815_4825_1_848 P f)

omit hf hc in
theorem ec85815_4825_1_872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_69 ec85815_4825_1_255 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_69 ec85815_4825_1_26 ec85815_4825_1_255 (ec85815_4825_1_857 P f)

omit hf hc in
theorem ec85815_4825_1_878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_36 ec85815_4825_1_136 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_36 ec85815_4825_1_149 ec85815_4825_1_136 (ec85815_4825_1_872 P f)

omit hf hc in
theorem ec85815_4825_1_879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) ec85815_4825_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 ec85815_4825_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f ec85815_4825_1_36 ec85815_4825_1_149 ec85815_4825_1_136 (ec85815_4825_1_872 P f)

omit hf hc in
theorem ec85815_4825_1_889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) ec85815_4825_1_13 ec85815_4825_1_98 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_665 P f ec85815_4825_1_13 ec85815_4825_1_28 ec85815_4825_1_98 (ec85815_4825_1_878 P f)

omit hf hc in
theorem ec85815_4825_1_890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4825_1_149) (Nat.mul (nat_lit 100) ec85815_4825_1_273) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_676 P f ec85815_4825_1_149 ec85815_4825_1_273 (nat_lit 100) (ec85815_4825_1_879 P f)

omit hf hc in
theorem ec85815_4825_1_899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) ec85815_4825_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4825_1_249 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_667 P f (nat_lit 1) ec85815_4825_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2606355472304291448)) (ec85815_4825_1_889 P f)

omit hf hc in
theorem ec85815_4825_1_900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_249 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_663 P f (nat_lit 1) ec85815_4825_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2606355472304291448)) (ec85815_4825_1_889 P f)

omit hf hc in
theorem ec85815_4825_1_911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4825_1_53)) (Nat.mul (nat_lit 69) ec85815_4825_1_263) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_669 P f ec85815_4825_1_53 ec85815_4825_1_263 (nat_lit 69) (ec85815_4825_1_900 P f)

omit hf hc in
theorem ec85815_4825_1_912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4825_1_53 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add (nat_lit 0) ec85815_4825_1_262) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_671 P f OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4825_1_53 (nat_lit 0) ec85815_4825_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4825_1_668 P f)) (ec85815_4825_1_899 P f)

omit hf hc in
theorem ec85815_4825_1_913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add (nat_lit 0) ec85815_4825_1_262) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_912 P f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_4825_1_914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_668 P f) ec85815_4825_1_160 ec85815_4825_1_281 → @LT.lt.{0} Real Real.instLT ec85815_4825_1_75 ec85815_4825_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_268 ec85815_4825_1_281) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_671 P f ec85815_4825_1_75 ec85815_4825_1_160 ec85815_4825_1_268 ec85815_4825_1_281 (ec85815_4825_1_911 P f)

omit hf hc in
theorem ec85815_4825_1_920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 176076987873439743)) ec85815_4825_1_269) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_269 Bool.true (nat_lit 176076987873439743) (ec85815_4825_1_913 P f)

omit hf hc in
theorem ec85815_4825_1_921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_443 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_276 ec85815_4825_1_443) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_276 ec85815_4825_1_443 Bool.true Bool.true (ec85815_4825_1_920 P f)

omit hf hc in
theorem ec85815_4825_1_1001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_4825_1_141 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_294 ec85815_4825_1_300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_866 P f (ec85815_4825_1_838 P f)

omit hf hc in
theorem ec85815_4825_1_1002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_294 ec85815_4825_1_300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1001 P f (ec85815_4825_1_5 P).1

omit hf hc in
theorem ec85815_4825_1_1005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 654049179)) ec85815_4825_1_461) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_461 Bool.false (nat_lit 654049179) (ec85815_4825_1_1002 P f)

omit hf hc in
theorem ec85815_4825_1_1013 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_591 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_464 ec85815_4825_1_591) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_464 ec85815_4825_1_591 Bool.false Bool.true (ec85815_4825_1_1005 P f)

omit hf hc in
theorem ec85815_4825_1_1056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @LT.lt.{0} Real Real.instLT ec85815_4825_1_75 ec85815_4825_1_160 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_268 ec85815_4825_1_281) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_914 P f (ec85815_4825_1_890 P f)

omit hf hc in
theorem ec85815_4825_1_1057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_268 ec85815_4825_1_281) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1056 P f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_4825_1_1061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 2561779828223999)) ec85815_4825_1_436) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_436 Bool.true (nat_lit 2561779828223999) (ec85815_4825_1_1057 P f)

omit hf hc in
theorem ec85815_4825_1_1113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_276 ec85815_4825_1_443) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_921 P f (ec85815_4825_1_1061 P f)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec27420_3653_1_142 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_59

omit hy in
theorem ec27420_3653_1_148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec27420_3653_1_74 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec27420_3653_1_74 P)).1 (ec27420_3653_1_6 P).2

omit hy in
@[reducible] noncomputable def ec27420_3653_1_149 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_72

omit hy in
@[reducible] noncomputable def ec27420_3653_1_185 :
    Nat :=
  Nat.add ec27420_3653_1_140 ec27420_3653_1_149

omit hy in
@[reducible] noncomputable def ec27420_3653_1_203 :
    Nat :=
  Nat.add ec27420_3653_1_184 ec27420_3653_1_142

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


