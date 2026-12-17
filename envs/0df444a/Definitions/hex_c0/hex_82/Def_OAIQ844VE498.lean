-- Prove2me | Definitions.hex_c0.hex_82.Def_OAIQ844VE498
-- name    : OAIQ844VE498
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:05:16.572627+00:00
-- url     : https://prove2.me/theorems/c0825cca-9887-56fd-ad3f-c57c8485e3e7
-- title:
--   Definitions bundle OAIQ844VE498 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 102 declarations of OpenAI's Lean: 10 definitions and 92 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_174`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_98`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE490`, `OAIQ844VE491`, `OAIQ844VE492` and `OAIQ844VE493` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE503`, `OAIQ844VE504`, `OAIQ844VE505`, `OAIQ844VE506` and `OAIQ844VE508`.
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
theorem ec85815_4452_1_1449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_774) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_774 ec85815_4452_1_51 (ec85815_4452_1_1361 P C f m ν t D) (ec85815_4452_1_1434 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1317 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec85815_4452_1_111) (Nat.mul (nat_lit 70) ec85815_4452_1_571) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1337 P m t D (nat_lit 70) (ec85815_4452_1_1463 P m t D)

omit hf hc in
theorem ec85815_4452_1_1481 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_4452_1_51)) (Nat.mul (nat_lit 3) ec85815_4452_1_1049) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1383 P C f m ν t D ec85815_4452_1_51 ec85815_4452_1_1049 (nat_lit 3) (ec85815_4452_1_1449 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_455 ec85815_4452_1_847 → @Eq.{1} Real ec85815_4452_1_51 ec85815_4452_1_455 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1049 ec85815_4452_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D ec85815_4452_1_51 ec85815_4452_1_455 ec85815_4452_1_1049 ec85815_4452_1_847 (ec85815_4452_1_1449 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_746 ec85815_4452_1_786) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1489 P m t D (ec85815_4452_1_843 D)

omit hf hc in
theorem ec85815_4452_1_1499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_54) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_754) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_754 ec85815_4452_1_54 (ec85815_4452_1_1360 P C f m ν t D) (ec85815_4452_1_1450 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 13107199)) ec85815_4452_1_1034) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_1034 Bool.false (nat_lit 13107199) (ec85815_4452_1_1491 P m t D)

omit hf hc in
theorem ec85815_4452_1_1505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_56) ec85815_4452_1_1057 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_95 ec85815_4452_1_56)) (Nat.add ec85815_4452_1_1055 ec85815_4452_1_1057) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1376 P C f m ν t D ec85815_4452_1_95 ec85815_4452_1_56 ec85815_4452_1_1055 ec85815_4452_1_1057 (ec85815_4452_1_1481 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_96 ec85815_4452_1_61) ec85815_4452_1_1190 → @Eq.{1} Real ec85815_4452_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_96 ec85815_4452_1_61) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1044 ec85815_4452_1_1190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D ec85815_4452_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_96 ec85815_4452_1_61) ec85815_4452_1_1044 ec85815_4452_1_1190 (ec85815_4452_1_1499 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real ec85815_4452_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_4452_1_61) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1080 ec85815_4452_1_1053) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1378 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_4452_1_61) ec85815_4452_1_56 ec85815_4452_1_1080 ec85815_4452_1_1053 (ec85815_4452_1_1383 P C f m ν t D ec85815_4452_1_61 ec85815_4452_1_1063 (nat_lit 3) (ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_796 ec85815_4452_1_61 (ec85815_4452_1_1367 P C f m ν t D) (ec85815_4452_1_1372 P C f m ν t D))) (ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_785 ec85815_4452_1_56 (ec85815_4452_1_1363 P C f m ν t D) (ec85815_4452_1_1417 P C f m ν t D))

omit hf hc in
theorem ec85815_4452_1_1523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1080 ec85815_4452_1_1053) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1522 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 125) (nat_lit 3) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4452_1_1528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_97 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_741) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_741 (ec85815_4452_1_97 m) (ec85815_4452_1_1359 P C f m ν t D) (ec85815_4452_1_1500 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_898 P) (Nat.add ec85815_4452_1_553 ec85815_4452_1_518) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1516 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_898 P) ec85815_4452_1_475 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_898 P) ec85815_4452_1_522 (ec85815_4452_1_171 P) ec85815_4452_1_342 ec85815_4452_1_246 (ec85815_4452_1_899 P ec85815_4452_1_65 ec85815_4452_1_522 (ec85815_4452_1_469 P) (ec85815_4452_1_900 P)) (ec85815_4452_1_901 P (nat_lit 1) (ec85815_4452_1_171 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec85815_4452_1_1227 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_4452_1_507 (ec85815_4452_1_66 P) (ec85815_4452_1_537 P) ec85815_4452_1_1362)))

omit hf hc in
theorem ec85815_4452_1_1533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1192 Bool.false (nat_lit 12799) (ec85815_4452_1_1523 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_4452_1_196 (ec85815_4452_1_211 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_212 (ec85815_4452_1_831 P) (Nat.add ec85815_4452_1_553 ec85815_4452_1_518) ec85815_4452_1_196 (ec85815_4452_1_211 P) (Nat.mul (nat_lit 3519) ec85815_4452_1_311) (Nat.mul (nat_lit 256) ec85815_4452_1_265) (ec85815_4452_1_905 P ec85815_4452_1_111 ec85815_4452_1_311 (nat_lit 3519) (ec85815_4452_1_901 P ec85815_4452_1_39 ec85815_4452_1_111 (ec85815_4452_1_331 P) (ec85815_4452_1_1167 P))) (ec85815_4452_1_903 P (ec85815_4452_1_171 P) ec85815_4452_1_265 (nat_lit 256) (ec85815_4452_1_899 P (nat_lit 1) (ec85815_4452_1_171 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec85815_4452_1_1227 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_4452_1_1532 P)

omit hf hc in
theorem ec85815_4452_1_1538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_781 f) ec85815_4452_1_869 → @LE.le.{0} Real Real.instLE (ec85815_4452_1_97 m) (ec85815_4452_1_781 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1039 ec85815_4452_1_869) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1384 P C f m ν t D (ec85815_4452_1_97 m) (ec85815_4452_1_781 f) ec85815_4452_1_1039 ec85815_4452_1_869 (ec85815_4452_1_1528 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_726 P) (Nat.add ec85815_4452_1_287 ec85815_4452_1_347) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_726 P) ec85815_4452_1_196 (ec85815_4452_1_211 P) ec85815_4452_1_287 ec85815_4452_1_347 (ec85815_4452_1_733 P ec85815_4452_1_111 ec85815_4452_1_265 (nat_lit 3519) (ec85815_4452_1_723 P (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec85815_4452_1_1166 P))) (ec85815_4452_1_740 P (ec85815_4452_1_171 P) ec85815_4452_1_311 (nat_lit 256) (ec85815_4452_1_725 P ec85815_4452_1_39 (ec85815_4452_1_171 P) ec85815_4452_1_320 (ec85815_4452_1_1085 P))) (ec85815_4452_1_1536 P)

omit hf hc in
theorem ec85815_4452_1_1544 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_726 P) ec85815_4452_1_541 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_726 P) (Nat.add ec85815_4452_1_513 ec85815_4452_1_541) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_726 P) ec85815_4452_1_513 ec85815_4452_1_541 Bool.true Bool.false (ec85815_4452_1_1543 P)

omit hf hc in
theorem ec85815_4452_1_1546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) ec85815_4452_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_720) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_720 ec85815_4452_1_62 (ec85815_4452_1_1357 P C f m ν t D) (ec85815_4452_1_1527 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_720) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_720 ec85815_4452_1_62 (ec85815_4452_1_1357 P C f m ν t D) (ec85815_4452_1_1527 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1193 ec85815_4452_1_1154) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1193 ec85815_4452_1_1154 Bool.false Bool.false (ec85815_4452_1_1533 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_726 P) (Nat.add ec85815_4452_1_513 ec85815_4452_1_541) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1544 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_4452_1_726 P) ec85815_4452_1_499 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_726 P) (ec85815_4452_1_171 P) (ec85815_4452_1_93 P) ec85815_4452_1_315 ec85815_4452_1_365 (ec85815_4452_1_723 P ec85815_4452_1_39 (ec85815_4452_1_171 P) ec85815_4452_1_320 (ec85815_4452_1_1085 P)) (ec85815_4452_1_725 P ec85815_4452_1_65 (ec85815_4452_1_93 P) (ec85815_4452_1_480 P) (ec85815_4452_1_727 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4452_1_66 P) (ec85815_4452_1_26 P) (ec85815_4452_1_34 P) (ec85815_4452_1_1364 P))))

omit hf hc in
theorem ec85815_4452_1_1560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_4452_1_196 (ec85815_4452_1_179 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_212 (ec85815_4452_1_636 P) ec85815_4452_1_800 ec85815_4452_1_196 (ec85815_4452_1_179 P) ec85815_4452_1_292 ec85815_4452_1_397 (ec85815_4452_1_740 P ec85815_4452_1_111 ec85815_4452_1_246 (nat_lit 3519) (ec85815_4452_1_725 P (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec85815_4452_1_1166 P))) (ec85815_4452_1_733 P (ec85815_4452_1_93 P) ec85815_4452_1_342 (nat_lit 256) (ec85815_4452_1_723 P ec85815_4452_1_65 (ec85815_4452_1_93 P) (ec85815_4452_1_480 P) (ec85815_4452_1_727 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_4452_1_1559 P)

omit hf hc in
theorem ec85815_4452_1_1561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_95 ec85815_4452_1_56)) (Nat.add ec85815_4452_1_1055 ec85815_4452_1_1057) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1505 P C f m ν t D (ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_785 ec85815_4452_1_56 (ec85815_4452_1_1363 P C f m ν t D) (ec85815_4452_1_1417 P C f m ν t D))

omit hf hc in
theorem ec85815_4452_1_1562 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_476 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_688) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_688 (ec85815_4452_1_476 f) (ec85815_4452_1_1356 P C f m ν t D) (ec85815_4452_1_1547 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_476 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_688) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_688 (ec85815_4452_1_476 f) (ec85815_4452_1_1356 P C f m ν t D) (ec85815_4452_1_1547 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_853 P) (Nat.add ec85815_4452_1_282 ec85815_4452_1_398) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_4452_1_853 P) ec85815_4452_1_196 (ec85815_4452_1_179 P) ec85815_4452_1_282 ec85815_4452_1_398 (ec85815_4452_1_858 P ec85815_4452_1_111 ec85815_4452_1_236 (nat_lit 3519) (ec85815_4452_1_852 P (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec85815_4452_1_1221 P))) (ec85815_4452_1_859 P (ec85815_4452_1_93 P) ec85815_4452_1_362 (nat_lit 256) (ec85815_4452_1_846 P ec85815_4452_1_81 (ec85815_4452_1_93 P) (ec85815_4452_1_659 P) (ec85815_4452_1_848 P))) (ec85815_4452_1_1560 P)

omit hf hc in
theorem ec85815_4452_1_1566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_853 P) (Nat.mul (Nat.succ (nat_lit 299)) ec85815_4452_1_534) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_862 P ec85815_4452_1_534 Bool.true (nat_lit 299) (ec85815_4452_1_1565 P)

omit hf hc in
theorem ec85815_4452_1_1567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_853 P) ec85815_4452_1_563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_853 P) (Nat.add ec85815_4452_1_564 ec85815_4452_1_563) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_4452_1_853 P) ec85815_4452_1_564 ec85815_4452_1_563 Bool.true Bool.false (ec85815_4452_1_1566 P)

omit hf hc in
theorem ec85815_4452_1_1570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_853 P) (Nat.add ec85815_4452_1_564 ec85815_4452_1_563) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1567 P (ec85815_4452_1_862 P ec85815_4452_1_528 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_4452_1_853 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_4452_1_93 P)) (ec85815_4452_1_462 P) ec85815_4452_1_390 ec85815_4452_1_283 (ec85815_4452_1_858 P (ec85815_4452_1_93 P) ec85815_4452_1_354 (nat_lit 300) (ec85815_4452_1_852 P ec85815_4452_1_81 (ec85815_4452_1_93 P) (ec85815_4452_1_659 P) (ec85815_4452_1_848 P))) (ec85815_4452_1_846 P ec85815_4452_1_47 (ec85815_4452_1_462 P) ec85815_4452_1_289 (ec85815_4452_1_1142 P)) (ec85815_4452_1_373 P).2.1))

omit hf hc in
theorem ec85815_4452_1_1572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_62 ec85815_4452_1_1035 → @Eq.{1} Real ec85815_4452_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_95 ec85815_4452_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1186 ec85815_4452_1_1035) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1378 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_95 ec85815_4452_1_56) ec85815_4452_1_62 ec85815_4452_1_1186 ec85815_4452_1_1035 (ec85815_4452_1_1561 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_62) ec85815_4452_1_1033 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_476 f) ec85815_4452_1_62)) (Nat.add ec85815_4452_1_1030 ec85815_4452_1_1033) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1376 P C f m ν t D (ec85815_4452_1_476 f) ec85815_4452_1_62 ec85815_4452_1_1030 ec85815_4452_1_1033 (ec85815_4452_1_1562 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_4452_1_188 (ec85815_4452_1_487 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec85815_4452_1_166 (ec85815_4452_1_783 P) (Nat.add ec85815_4452_1_564 ec85815_4452_1_563) ec85815_4452_1_188 (ec85815_4452_1_487 P) (Nat.mul (nat_lit 263925) ec85815_4452_1_243) (Nat.mul (nat_lit 64) ec85815_4452_1_325) (ec85815_4452_1_859 P ec85815_4452_1_111 ec85815_4452_1_243 (nat_lit 263925) (ec85815_4452_1_846 P (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec85815_4452_1_1221 P))) (ec85815_4452_1_858 P (ec85815_4452_1_462 P) ec85815_4452_1_325 (nat_lit 64) (ec85815_4452_1_852 P ec85815_4452_1_47 (ec85815_4452_1_462 P) ec85815_4452_1_289 (ec85815_4452_1_1142 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec85815_4452_1_1570 P)

omit hf hc in
theorem ec85815_4452_1_1590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) (Nat.add ec85815_4452_1_369 ec85815_4452_1_435) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1021 P ec85815_4452_1_188 (ec85815_4452_1_487 P) ec85815_4452_1_369 ec85815_4452_1_435 (ec85815_4452_1_1024 P ec85815_4452_1_111 ec85815_4452_1_319 (nat_lit 263925) (ec85815_4452_1_1019 P (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec85815_4452_1_1315 P))) (ec85815_4452_1_1022 P (ec85815_4452_1_462 P) ec85815_4452_1_405 (nat_lit 64) (ec85815_4452_1_1018 P ec85815_4452_1_170 (ec85815_4452_1_462 P) ec85815_4452_1_793 (ec85815_4452_1_1017 P))) (ec85815_4452_1_1579 P)

omit hf hc in
theorem ec85815_4452_1_1591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) (Nat.mul (Nat.succ (nat_lit 9)) ec85815_4452_1_610) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1026 P ec85815_4452_1_610 Bool.true (nat_lit 9) (ec85815_4452_1_1590 P)

omit hf hc in
theorem ec85815_4452_1_1592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) ec85815_4452_1_400 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) (Nat.add ec85815_4452_1_640 ec85815_4452_1_400) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1025 P ec85815_4452_1_640 ec85815_4452_1_400 Bool.true Bool.true (ec85815_4452_1_1591 P)

omit hf hc in
theorem ec85815_4452_1_1594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) (Nat.add ec85815_4452_1_640 ec85815_4452_1_400) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1592 P (ec85815_4452_1_1026 P ec85815_4452_1_367 Bool.true (nat_lit 2610577) (ec85815_4452_1_1021 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 (nat_lit 0) ec85815_4452_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1016 P)) (ec85815_4452_1_1338 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hf hc in
theorem ec85815_4452_1_1604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_780 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_625) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_625 (ec85815_4452_1_780 f) (ec85815_4452_1_1347 P C f m ν t D) (ec85815_4452_1_1596 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1608 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1016 P) (Nat.add ec85815_4452_1_799 ec85815_4452_1_794) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_4452_1_1025 P ec85815_4452_1_799 ec85815_4452_1_794 Bool.true Bool.true (ec85815_4452_1_1025 P ec85815_4452_1_414 ec85815_4452_1_618 Bool.false Bool.true (ec85815_4452_1_1026 P ec85815_4452_1_391 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_4452_1_1016 P) ec85815_4452_1_204 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_356 (nat_lit 0) (ec85815_4452_1_1019 P ec85815_4452_1_28 ec85815_4452_1_204 ec85815_4452_1_312 (ec85815_4452_1_1302 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_4452_1_1016 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec85815_4452_1_204 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec85815_4452_1_1026 P ec85815_4452_1_581 Bool.true (nat_lit 4095) (ec85815_4452_1_1021 P ec85815_4452_1_470 ec85815_4452_1_199 ec85815_4452_1_406 ec85815_4452_1_339 (ec85815_4452_1_1024 P ec85815_4452_1_455 ec85815_4452_1_380 (nat_lit 10) (ec85815_4452_1_1019 P ec85815_4452_1_77 ec85815_4452_1_455 ec85815_4452_1_491 (ec85815_4452_1_1224 P))) (ec85815_4452_1_1022 P ec85815_4452_1_111 ec85815_4452_1_307 (nat_lit 7) (ec85815_4452_1_1338 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec85815_4452_1_89 ec85815_4452_1_654 (Nat.add ec85815_4452_1_316 ec85815_4452_1_272) ec85815_4452_1_470 ec85815_4452_1_199 (Nat.mul (nat_lit 10) ec85815_4452_1_244) (Nat.mul (nat_lit 7) ec85815_4452_1_168) (ec85815_4452_1_742 ec85815_4452_1_455 ec85815_4452_1_244 (nat_lit 10) (ec85815_4452_1_724 ec85815_4452_1_45 ec85815_4452_1_455 ec85815_4452_1_284 ec85815_4452_1_730)) (ec85815_4452_1_739 ec85815_4452_1_111 ec85815_4452_1_168 (nat_lit 7) (ec85815_4452_1_721 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec85815_4452_1_1087)) (nat_lit 9) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_4452_1_729 ec85815_4452_1_474 ec85815_4452_1_200 ec85815_4452_1_316 ec85815_4452_1_272 (ec85815_4452_1_739 ec85815_4452_1_455 ec85815_4452_1_215 (nat_lit 100) (ec85815_4452_1_721 ec85815_4452_1_45 ec85815_4452_1_455 ec85815_4452_1_284 ec85815_4452_1_730)) (ec85815_4452_1_742 ec85815_4452_1_111 ec85815_4452_1_172 (nat_lit 70) (ec85815_4452_1_724 (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec85815_4452_1_1087)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))))) (ec85815_4452_1_1594 P)

omit hf hc in
theorem ec85815_4452_1_1611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_0 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_605) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_605 (ec85815_4452_1_0 f) (ec85815_4452_1_1346 P C f m ν t D) (ec85815_4452_1_1606 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_0 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_605) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_605 (ec85815_4452_1_0 f) (ec85815_4452_1_1346 P C f m ν t D) (ec85815_4452_1_1606 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_4452_1_595 (ec85815_4452_1_462 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 10725960) ec85815_4452_1_214 (ec85815_4452_1_977 P) (Nat.add ec85815_4452_1_799 ec85815_4452_1_794) ec85815_4452_1_595 (ec85815_4452_1_462 P) (Nat.add ec85815_4452_1_352 ec85815_4452_1_408) (ec85815_4452_1_281 ec85815_4452_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_4452_1_1016 P) ec85815_4452_1_204 ec85815_4452_1_466 ec85815_4452_1_352 ec85815_4452_1_408 (ec85815_4452_1_1018 P ec85815_4452_1_28 ec85815_4452_1_204 ec85815_4452_1_312 (ec85815_4452_1_1302 P)) (ec85815_4452_1_1022 P ec85815_4452_1_455 ec85815_4452_1_393 (nat_lit 64) (ec85815_4452_1_1018 P ec85815_4452_1_77 ec85815_4452_1_455 ec85815_4452_1_491 (ec85815_4452_1_1224 P)))) (ec85815_4452_1_1019 P ec85815_4452_1_170 (ec85815_4452_1_462 P) ec85815_4452_1_793 (ec85815_4452_1_1017 P)) (nat_lit 639) (@Eq.refl.{1} Bool Bool.true) (ec85815_4452_1_1608 P)

omit hf hc in
theorem ec85815_4452_1_1617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4452_1_0 f)) (Nat.mul (nat_lit 5) ec85815_4452_1_997) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1381 P C f m ν t D (ec85815_4452_1_0 f) ec85815_4452_1_997 (nat_lit 5) (ec85815_4452_1_1612 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4452_1_0 f))) (Nat.mul (nat_lit 10) ec85815_4452_1_996) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1383 P C f m ν t D (ec85815_4452_1_0 f) ec85815_4452_1_996 (nat_lit 10) (ec85815_4452_1_1611 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4452_1_443 P) ec85815_4452_1_208 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4452_1_443 P) ec85815_4452_1_208) (ec85815_4452_1_462 P) ec85815_4452_1_595 (ec85815_4452_1_79 (nat_lit 64) (ec85815_4452_1_443 P) ec85815_4452_1_111 (ec85815_4452_1_1366 P)) (ec85815_4452_1_1614 P)

omit hf hc in
theorem ec85815_4452_1_1622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_4452_1_208 (ec85815_4452_1_443 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_4452_1_443 P) ec85815_4452_1_208 (ec85815_4452_1_1621 P)

omit hf hc in
theorem ec85815_4452_1_1623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_440 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_586) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_586 (ec85815_4452_1_440 f) (ec85815_4452_1_1344 P C f m ν t D) (ec85815_4452_1_1613 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_440 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_586) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_586 (ec85815_4452_1_440 f) (ec85815_4452_1_1344 P C f m ν t D) (ec85815_4452_1_1613 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_440 f) ec85815_4452_1_992 → @Eq.{1} Real (ec85815_4452_1_440 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4452_1_0 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1001 ec85815_4452_1_992) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1378 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4452_1_0 f)) (ec85815_4452_1_440 f) ec85815_4452_1_1001 ec85815_4452_1_992 (ec85815_4452_1_1618 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_482 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_554) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_554 (ec85815_4452_1_482 f) (ec85815_4452_1_1341 P C f m ν t D) (ec85815_4452_1_1624 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_440 f)) ec85815_4452_1_993 → @Eq.{1} Real (ec85815_4452_1_482 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_440 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_988 ec85815_4452_1_993) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D (ec85815_4452_1_482 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_440 f)) ec85815_4452_1_988 ec85815_4452_1_993 (ec85815_4452_1_1629 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real ec85815_4452_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_95 ec85815_4452_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1186 ec85815_4452_1_1035) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1572 P C f m ν t D (ec85815_4452_1_1546 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1644 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1186 ec85815_4452_1_1035) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1643 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4452_1_1645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_476 f) ec85815_4452_1_62)) (Nat.add ec85815_4452_1_1030 ec85815_4452_1_1033) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1573 P C f m ν t D (ec85815_4452_1_1548 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1255 Bool.false (nat_lit 12799) (ec85815_4452_1_1644 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_780 f) ec85815_4452_1_1005 → @Eq.{1} Real (ec85815_4452_1_780 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_476 f) ec85815_4452_1_62) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1174 ec85815_4452_1_1005) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1378 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_476 f) ec85815_4452_1_62) (ec85815_4452_1_780 f) ec85815_4452_1_1174 ec85815_4452_1_1005 (ec85815_4452_1_1645 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_511 ec85815_4452_1_587) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1454 P m t D (ec85815_4452_1_1622 P)

omit hf hc in
theorem ec85815_4452_1_1658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.mul (Nat.succ (nat_lit 13107199)) ec85815_4452_1_832) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1275 P m t D ec85815_4452_1_832 Bool.true (nat_lit 13107199) (ec85815_4452_1_1656 P m t D)

omit hf hc in
theorem ec85815_4452_1_1662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_44 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_449) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_449 (ec85815_4452_1_44 D) (ec85815_4452_1_1303 P C f D) (ec85815_4452_1_1649 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) ec85815_4452_1_913 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1273 P m t D) (Nat.add ec85815_4452_1_861 ec85815_4452_1_913) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1277 P m t D ec85815_4452_1_861 ec85815_4452_1_913 Bool.true Bool.true (ec85815_4452_1_1658 P m t D)

omit hf hc in
theorem ec85815_4452_1_1664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_531 ec85815_4452_1_633) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1475 P m t D (ec85815_4452_1_1622 P)

omit hf hc in
theorem ec85815_4452_1_1665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.mul (Nat.succ (nat_lit 9849)) ec85815_4452_1_878) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1295 P m t D ec85815_4452_1_878 Bool.true (nat_lit 9849) (ec85815_4452_1_1664 P m t D)

omit hf hc in
theorem ec85815_4452_1_1666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1262 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1258 ec85815_4452_1_1262) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1258 ec85815_4452_1_1262 Bool.false Bool.false (ec85815_4452_1_1654 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) ec85815_4452_1_1036 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1289 P m t D) (Nat.add ec85815_4452_1_897 ec85815_4452_1_1036) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1291 P m t D ec85815_4452_1_897 ec85815_4452_1_1036 Bool.true Bool.false (ec85815_4452_1_1665 P m t D)

omit hf hc in
theorem ec85815_4452_1_1669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_873 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_434) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_434 (ec85815_4452_1_873 P C f) (ec85815_4452_1_1265 P C f D) (ec85815_4452_1_1660 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_44 D)) ec85815_4452_1_950 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_873 P C f) (ec85815_4452_1_44 D))) (Nat.add ec85815_4452_1_944 ec85815_4452_1_950) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1376 P C f m ν t D (ec85815_4452_1_873 P C f) (ec85815_4452_1_44 D) ec85815_4452_1_944 ec85815_4452_1_950 (ec85815_4452_1_1669 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_917 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_404) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_404 (ec85815_4452_1_917 P C f D) (ec85815_4452_1_1216 P C f D) (ec85815_4452_1_1671 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_442 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_364) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_364 (ec85815_4452_1_442 f) (ec85815_4452_1_1171 P C f D) (ec85815_4452_1_1679 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4452_1_0 f)) ec85815_4452_1_1003 → @Eq.{1} Real (ec85815_4452_1_442 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4452_1_0 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_916 ec85815_4452_1_1003) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D (ec85815_4452_1_442 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4452_1_0 f)) ec85815_4452_1_916 ec85815_4452_1_1003 (ec85815_4452_1_1683 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_440 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec85815_4452_1_0 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1001 ec85815_4452_1_992) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1627 P C f m ν t D (ec85815_4452_1_1623 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1001 ec85815_4452_1_992) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1730 P C f m ν t D (ec85815_4452_1_329 f).2.1

omit hf hc in
theorem ec85815_4452_1_1734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1160) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1160 Bool.false (nat_lit 12799) (ec85815_4452_1_1731 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_482 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_440 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_988 ec85815_4452_1_993) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1634 P C f m ν t D (ec85815_4452_1_1625 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_988 ec85815_4452_1_993) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1736 P C f m ν t D (ec85815_4452_1_446 f).1

omit hf hc in
theorem ec85815_4452_1_1740 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_780 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_476 f) ec85815_4452_1_62) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1174 ec85815_4452_1_1005) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1655 P C f m ν t D (ec85815_4452_1_1604 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1174 ec85815_4452_1_1005) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1740 P C f m ν t D ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_4452_1_755 f) (ec85815_4452_1_453 f) Bool.false (nat_lit 1000) (nat_lit 1) (ec85815_4452_1_743 f) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_4452_1_1158 P f hf))

omit hf hc in
theorem ec85815_4452_1_1742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1153) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1153 Bool.false (nat_lit 12799) (ec85815_4452_1_1737 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1232) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1232 Bool.false (nat_lit 12799) (ec85815_4452_1_1741 P C f m ν hf t D)

omit hf hc in
theorem ec85815_4452_1_1745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1155 ec85815_4452_1_1266) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1155 ec85815_4452_1_1266 Bool.false Bool.false (ec85815_4452_1_1742 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1752 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1233 ec85815_4452_1_1198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1233 ec85815_4452_1_1198 Bool.false Bool.false (ec85815_4452_1_1744 P C f m ν hf t D)

omit hf hc in
theorem ec85815_4452_1_1769 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_442 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_4452_1_0 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_916 ec85815_4452_1_1003) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1689 P C f m ν t D (ec85815_4452_1_1617 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1770 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_916 ec85815_4452_1_1003) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1769 P C f m ν t D (ec85815_4452_1_328 f).2.1

omit hf hc in
theorem ec85815_4452_1_1772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 25599)) ec85815_4452_1_1133) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1133 Bool.false (nat_lit 25599) (ec85815_4452_1_1770 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1138 ec85815_4452_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1138 ec85815_4452_1_1162 Bool.false Bool.false (ec85815_4452_1_1772 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_873 P C f) (ec85815_4452_1_44 D))) (Nat.add ec85815_4452_1_944 ec85815_4452_1_950) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1672 P C f m ν t D (ec85815_4452_1_1662 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_917 P C f D) ec85815_4452_1_936 → @Eq.{1} Real (ec85815_4452_1_917 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_873 P C f) (ec85815_4452_1_44 D)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1123 ec85815_4452_1_936) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1378 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_873 P C f) (ec85815_4452_1_44 D)) (ec85815_4452_1_917 P C f D) ec85815_4452_1_1123 ec85815_4452_1_936 (ec85815_4452_1_1776 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1794 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_917 P C f D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_873 P C f) (ec85815_4452_1_44 D)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1123 ec85815_4452_1_936) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1779 P C f m ν t D (ec85815_4452_1_1676 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1795 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1123 ec85815_4452_1_936) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1794 P C f m ν t D ((ec85815_4452_1_876 P C f D).2.2.2.2.2.2.2.2.2.2.1 (ec85815_4452_1_1437 P C f hf D h))

omit hf hc in
theorem ec85815_4452_1_1796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1196) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1196 Bool.false (nat_lit 12799) (ec85815_4452_1_1795 P C f m ν hf t D h)

omit hf hc in
theorem ec85815_4452_1_1803 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1138 ec85815_4452_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1773 P C f m ν t D (ec85815_4452_1_1734 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1809 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1233 ec85815_4452_1_1198) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1752 P C f m ν hf t D (ec85815_4452_1_1796 P C f m ν hf t D h)

omit hf hc in
theorem ec85815_4452_1_1810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1155 ec85815_4452_1_1266) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1745 P C f m ν t D (ec85815_4452_1_1803 P C f m ν t D)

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
@[reducible] noncomputable def ec27420_3653_1_98 :
    Nat :=
  ec27420_3653_1_93 (nat_lit 1)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_105 :
    Nat :=
  Nat.add (nat_lit 0) ec27420_3653_1_98

omit hy in
@[reducible] noncomputable def ec27420_3653_1_108 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_18

omit hy in
@[reducible] noncomputable def ec27420_3653_1_112 :
    Nat :=
  Nat.mul (nat_lit 100) ec27420_3653_1_108

omit hy in
@[reducible] noncomputable def ec27420_3653_1_130 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_47

omit hy in
@[reducible] noncomputable def ec27420_3653_1_165 :
    Nat :=
  Nat.add ec27420_3653_1_103 ec27420_3653_1_112

omit hy in
@[reducible] noncomputable def ec27420_3653_1_167 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19583999)) ec27420_3653_1_165

omit hy in
@[reducible] noncomputable def ec27420_3653_1_174 :
    Nat :=
  Nat.add ec27420_3653_1_125 ec27420_3653_1_130

omit hy in
@[reducible] noncomputable def ec27420_3653_1_177 :
    Nat :=
  ec27420_3653_1_3 ec27420_3653_1_174

omit hy in
@[reducible] noncomputable def ec27420_3653_1_205 :
    Nat :=
  Nat.add ec27420_3653_1_167 ec27420_3653_1_177

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


