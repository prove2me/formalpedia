-- Prove2me | Definitions.hex_9a.hex_b5.Def_OAIQ844VE549
-- name    : OAIQ844VE549
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T06:08:36.034739+00:00
-- url     : https://prove2.me/theorems/9ab5f420-1614-5b53-a7b3-304cfa4b7b2d
-- title:
--   Definitions bundle OAIQ844VE549 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 124 declarations of OpenAI's Lean: 5 definitions and 119 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_441`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_455`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_457`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_485`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_830`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE528`, `OAIQ844VE530`, `OAIQ844VE534`, `OAIQ844VE536` and `OAIQ844VE537` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE558` and `OAIQ844VE561`.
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
import Definitions.hex_e7.hex_9a.Def_OAIQ844VE528
import Definitions.hex_b6.hex_8f.Def_OAIQ844VE530
import Definitions.hex_87.hex_57.Def_OAIQ844VE534
import Definitions.hex_0b.hex_07.Def_OAIQ844VE536
import Definitions.hex_f8.hex_8f.Def_OAIQ844VE537

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_5526_1_2099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_66 ec85815_5526_1_1480 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec85815_5526_1_66) (Nat.mul n ec85815_5526_1_1480) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2086 P C f ec85815_5526_1_66 ec85815_5526_1_1480

omit hf hc in
theorem ec85815_5526_1_2140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2107 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2111 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_2107 ec85815_5526_1_2111) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_2107 ec85815_5526_1_2111

omit hf hc in
theorem ec85815_5526_1_2141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2107 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2111 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_2107 ec85815_5526_1_2111) (Bool.or Bool.true t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2140 P C f Bool.true

omit hf hc in
theorem ec85815_5526_1_2142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2107 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2111 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_2107 ec85815_5526_1_2111) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2141 P C f Bool.true

omit hf hc in
theorem ec85815_5526_1_2177 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_103 P) ec85815_5526_1_1234 → @LE.le.{0} Real Real.instLE (ec85815_5526_1_152 P) (ec85815_5526_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1497 ec85815_5526_1_1234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2088 P C f (ec85815_5526_1_152 P) (ec85815_5526_1_103 P) ec85815_5526_1_1497 ec85815_5526_1_1234 (ec85815_5526_1_2138 P C f)

omit hf hc in
theorem ec85815_5526_1_2246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_152 P) ec85815_5526_1_1499 → @LE.le.{0} Real Real.instLE ec85815_5526_1_594 (ec85815_5526_1_152 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1495 ec85815_5526_1_1499) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2088 P C f ec85815_5526_1_594 (ec85815_5526_1_152 P) ec85815_5526_1_1495 ec85815_5526_1_1499 (ec85815_5526_1_2202 P C f)

omit hf hc in
theorem ec85815_5526_1_2329 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_66)) ec85815_5526_1_1480 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2094 P C f ec85815_5526_1_66 ec85815_5526_1_1480 (ec85815_5526_1_2280 P C f)

omit hf hc in
theorem ec85815_5526_1_2330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_5526_1_66) (Nat.mul (nat_lit 3) ec85815_5526_1_1480) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2099 P C f (nat_lit 3) (ec85815_5526_1_2280 P C f)

omit hf hc in
theorem ec85815_5526_1_2331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec85815_5526_1_66) (Nat.mul (nat_lit 256) ec85815_5526_1_1480) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2099 P C f (nat_lit 256) (ec85815_5526_1_2280 P C f)

omit hf hc in
theorem ec85815_5526_1_2332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5526_1_66)) (Nat.mul (nat_lit 6) ec85815_5526_1_1481) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2095 P C f ec85815_5526_1_66 ec85815_5526_1_1481 (nat_lit 6) (ec85815_5526_1_2281 P C f)

omit hf hc in
theorem ec85815_5526_1_2400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_79 ec85815_5526_1_1192 → @Eq.{1} Real ec85815_5526_1_79 ec85815_5526_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1480 ec85815_5526_1_1192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f ec85815_5526_1_113 ec85815_5526_1_79 ec85815_5526_1_1480 ec85815_5526_1_1192 (ec85815_5526_1_2329 P C f)

omit hf hc in
theorem ec85815_5526_1_2401 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_70 ec85815_5526_1_1207 → @Eq.{1} Real ec85815_5526_1_70 ec85815_5526_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1492 ec85815_5526_1_1207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f ec85815_5526_1_132 ec85815_5526_1_70 ec85815_5526_1_1492 ec85815_5526_1_1207 (ec85815_5526_1_2332 P C f)

omit hf hc in
theorem ec85815_5526_1_2441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_5526_1_50 f))) (Nat.mul (nat_lit 5) ec85815_5526_1_1472) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2095 P C f (ec85815_5526_1_50 f) ec85815_5526_1_1472 (nat_lit 5) (ec85815_5526_1_2379 P C f)

omit hf hc in
theorem ec85815_5526_1_2484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_509 f) ec85815_5526_1_1448 → @Eq.{1} Real (ec85815_5526_1_509 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_5526_1_50 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1478 ec85815_5526_1_1448) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_5526_1_50 f)) (ec85815_5526_1_509 f) ec85815_5526_1_1478 ec85815_5526_1_1448 (ec85815_5526_1_2441 P C f)

omit hf hc in
theorem ec85815_5526_1_2495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE ec85815_5526_1_594 (ec85815_5526_1_152 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1495 ec85815_5526_1_1499) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2246 P C f (ec85815_5526_1_2136 P C f)

omit hf hc in
theorem ec85815_5526_1_2521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1495 ec85815_5526_1_1499) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2495 P C f (ec85815_5526_1_2022 P)

omit hf hc in
theorem ec85815_5526_1_2557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2264924159999)) ec85815_5526_1_1748) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1748 Bool.false (nat_lit 2264924159999) (ec85815_5526_1_2521 P C f)

omit hf hc in
theorem ec85815_5526_1_2570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5526_1_71)) (Nat.mul (nat_lit 6) ec85815_5526_1_1456) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2095 P C f ec85815_5526_1_71 ec85815_5526_1_1456 (nat_lit 6) (ec85815_5526_1_2535 P C f)

omit hf hc in
theorem ec85815_5526_1_2571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec85815_5526_1_71) (Nat.mul (nat_lit 3) ec85815_5526_1_1454) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2086 P C f ec85815_5526_1_71 ec85815_5526_1_1454 (nat_lit 3) (ec85815_5526_1_2537 P C f)

omit hf hc in
theorem ec85815_5526_1_2611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_70) ec85815_5526_1_1208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_144 ec85815_5526_1_70)) (Nat.add ec85815_5526_1_1463 ec85815_5526_1_1208) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2096 P C f ec85815_5526_1_144 ec85815_5526_1_70 ec85815_5526_1_1463 ec85815_5526_1_1208 (ec85815_5526_1_2570 P C f)

omit hf hc in
theorem ec85815_5526_1_2613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_76 ec85815_5526_1_1462 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_141 ec85815_5526_1_76) (Nat.add ec85815_5526_1_1464 ec85815_5526_1_1462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2087 P C f ec85815_5526_1_141 ec85815_5526_1_76 ec85815_5526_1_1464 ec85815_5526_1_1462 (ec85815_5526_1_2571 P C f)

omit hf hc in
theorem ec85815_5526_1_2668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_118 P) ec85815_5526_1_1228 → @Eq.{1} Real (ec85815_5526_1_647 P) (ec85815_5526_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1434 ec85815_5526_1_1228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2092 P C f (ec85815_5526_1_647 P) (ec85815_5526_1_118 P) ec85815_5526_1_1434 ec85815_5526_1_1228 (ec85815_5526_1_2638 P C f)

omit hf hc in
theorem ec85815_5526_1_2724 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_141 ec85815_5526_1_76) ec85815_5526_1_1731 → @Eq.{1} Real ec85815_5526_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_141 ec85815_5526_1_76) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1428 ec85815_5526_1_1731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2092 P C f ec85815_5526_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_141 ec85815_5526_1_76) ec85815_5526_1_1428 ec85815_5526_1_1731 (ec85815_5526_1_2688 P C f)

omit hf hc in
theorem ec85815_5526_1_2773 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_509 f)) ec85815_5526_1_1444 → @Eq.{1} Real (ec85815_5526_1_550 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_509 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1422 ec85815_5526_1_1444) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2092 P C f (ec85815_5526_1_550 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_509 f)) ec85815_5526_1_1422 ec85815_5526_1_1444 (ec85815_5526_1_2736 P C f)

omit hf hc in
theorem ec85815_5526_1_2814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_691 P) ec85815_5526_1_1343 → @Eq.{1} Real (ec85815_5526_1_691 P) (ec85815_5526_1_633 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1417 ec85815_5526_1_1343) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_633 P) (ec85815_5526_1_691 P) ec85815_5526_1_1417 ec85815_5526_1_1343 (ec85815_5526_1_2783 P C f)

omit hf hc in
theorem ec85815_5526_1_2946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_647 P) ec85815_5526_1_1432 → @Eq.{1} Real (ec85815_5526_1_685 P) (ec85815_5526_1_647 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1395 ec85815_5526_1_1432) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2092 P C f (ec85815_5526_1_685 P) (ec85815_5526_1_647 P) ec85815_5526_1_1395 ec85815_5526_1_1432 (ec85815_5526_1_2923 P C f)

omit hf hc in
theorem ec85815_5526_1_2953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_509 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_5526_1_50 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1478 ec85815_5526_1_1448) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2484 P C f (ec85815_5526_1_2596 P C f)

omit hf hc in
theorem ec85815_5526_1_2954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1478 ec85815_5526_1_1448) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2953 P C f (ec85815_5526_1_369 f).2.1

omit hf hc in
theorem ec85815_5526_1_2955 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_141 ec85815_5526_1_76) (Nat.add ec85815_5526_1_1464 ec85815_5526_1_1462) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2613 P C f (ec85815_5526_1_2468 P C f)

omit hf hc in
theorem ec85815_5526_1_2970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1733) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1733 Bool.false (nat_lit 2559) (ec85815_5526_1_2954 P C f)

omit hf hc in
theorem ec85815_5526_1_2995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1850 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1738 ec85815_5526_1_1850) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1738 ec85815_5526_1_1850 Bool.false Bool.false (ec85815_5526_1_2970 P C f)

omit hf hc in
theorem ec85815_5526_1_3008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_78 P)) ec85815_5526_1_1367 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_691 P) (ec85815_5526_1_78 P))) (Nat.add ec85815_5526_1_1345 ec85815_5526_1_1367) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2096 P C f (ec85815_5526_1_691 P) (ec85815_5526_1_78 P) ec85815_5526_1_1345 ec85815_5526_1_1367 (ec85815_5526_1_2998 P C f)

omit hf hc in
theorem ec85815_5526_1_3064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_550 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_509 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1422 ec85815_5526_1_1444) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2773 P C f (ec85815_5526_1_2597 P C f)

omit hf hc in
theorem ec85815_5526_1_3066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1422 ec85815_5526_1_1444) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3064 P C f (ec85815_5526_1_506 f).1

omit hf hc in
theorem ec85815_5526_1_3076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1717) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1717 Bool.false (nat_lit 2559) (ec85815_5526_1_3066 P C f)

omit hf hc in
theorem ec85815_5526_1_3101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec85815_5526_1_684 P)) (Nat.mul (nat_lit 5) ec85815_5526_1_1264) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2086 P C f (ec85815_5526_1_684 P) ec85815_5526_1_1264 (nat_lit 5) (ec85815_5526_1_3095 P C f)

omit hf hc in
theorem ec85815_5526_1_3127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_685 P) (ec85815_5526_1_647 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1395 ec85815_5526_1_1432) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2946 P C f (ec85815_5526_1_2640 P C f)

omit hf hc in
theorem ec85815_5526_1_3128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1395 ec85815_5526_1_1432) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3127 P C f (ec85815_5526_1_669 P)

omit hf hc in
theorem ec85815_5526_1_3133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_72 P) ec85815_5526_1_1407 → @LE.le.{0} Real Real.instLE (ec85815_5526_1_529 P) (ec85815_5526_1_72 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1225 ec85815_5526_1_1407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2088 P C f (ec85815_5526_1_529 P) (ec85815_5526_1_72 P) ec85815_5526_1_1225 ec85815_5526_1_1407 (ec85815_5526_1_3123 P C f)

omit hf hc in
theorem ec85815_5526_1_3142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 360) ec85815_5526_1_1218) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2095 P C f (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1218 (nat_lit 360) (ec85815_5526_1_3129 P C f)

omit hf hc in
theorem ec85815_5526_1_3143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 350) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 350) ec85815_5526_1_1217) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2086 P C f (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1217 (nat_lit 350) (ec85815_5526_1_3130 P C f)

omit hf hc in
theorem ec85815_5526_1_3144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1705) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1705 Bool.false (nat_lit 2559) (ec85815_5526_1_3128 P C f)

omit hf hc in
theorem ec85815_5526_1_3157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_64 P))) ec85815_5526_1_1229 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2094 P C f (ec85815_5526_1_64 P) ec85815_5526_1_1229 (ec85815_5526_1_3143 P C f)

omit hf hc in
theorem ec85815_5526_1_3166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_633 P) ec85815_5526_1_1415 → @Eq.{1} Real (ec85815_5526_1_633 P) (ec85815_5526_1_91 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1229 ec85815_5526_1_1415) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_91 P) (ec85815_5526_1_633 P) ec85815_5526_1_1229 ec85815_5526_1_1415 (ec85815_5526_1_3157 P C f)

omit hf hc in
theorem ec85815_5526_1_3167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_5526_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_141 ec85815_5526_1_76) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1428 ec85815_5526_1_1731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2724 P C f (ec85815_5526_1_2955 P C f)

omit hf hc in
theorem ec85815_5526_1_3168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1428 ec85815_5526_1_1731) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3167 P C f (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 1000) (nat_lit 3) (nat_lit 2) (nat_lit 125) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_5526_1_3175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_5526_1_152 P) (ec85815_5526_1_103 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1497 ec85815_5526_1_1234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2177 P C f (ec85815_5526_1_3116 P C f)

omit hf hc in
theorem ec85815_5526_1_3179 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_5526_1_519)) (Nat.mul (nat_lit 594) ec85815_5526_1_1177) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2095 P C f ec85815_5526_1_519 ec85815_5526_1_1177 (nat_lit 594) (ec85815_5526_1_3163 P C f)

omit hf hc in
theorem ec85815_5526_1_3183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1814) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1814 Bool.false (nat_lit 2559) (ec85815_5526_1_3168 P C f)

omit hf hc in
theorem ec85815_5526_1_3185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1497 ec85815_5526_1_1234) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3175 P C f (ec85815_5526_1_2024 P)

omit hf hc in
theorem ec85815_5526_1_3194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_594 ec85815_5526_1_1489 → @Eq.{1} Real ec85815_5526_1_594 ec85815_5526_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1167 ec85815_5526_1_1489) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f ec85815_5526_1_65 ec85815_5526_1_594 ec85815_5526_1_1167 ec85815_5526_1_1489 (ec85815_5526_1_3178 P C f)

omit hf hc in
theorem ec85815_5526_1_3195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_125 ec85815_5526_1_1493 → @LE.le.{0} Real Real.instLE ec85815_5526_1_546 ec85815_5526_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1193 ec85815_5526_1_1493) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2088 P C f ec85815_5526_1_546 ec85815_5526_1_125 ec85815_5526_1_1193 ec85815_5526_1_1493 (ec85815_5526_1_3179 P C f)

omit hf hc in
theorem ec85815_5526_1_3196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2264924159999)) ec85815_5526_1_1689) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1689 Bool.false (nat_lit 2264924159999) (ec85815_5526_1_3185 P C f)

omit hf hc in
theorem ec85815_5526_1_3197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1663 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1815 ec85815_5526_1_1663) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1815 ec85815_5526_1_1663 Bool.false Bool.false (ec85815_5526_1_3183 P C f)

omit hf hc in
theorem ec85815_5526_1_3206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1646 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1692 ec85815_5526_1_1646) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1692 ec85815_5526_1_1646 Bool.false Bool.false (ec85815_5526_1_3196 P C f)

omit hf hc in
theorem ec85815_5526_1_3220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_691 P) (ec85815_5526_1_633 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1417 ec85815_5526_1_1343) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2814 P C f (ec85815_5526_1_3000 P C f)

omit hf hc in
theorem ec85815_5526_1_3221 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1417 ec85815_5526_1_1343) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3220 P C f (ec85815_5526_1_668 P)

omit hf hc in
theorem ec85815_5526_1_3225 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1688) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1688 Bool.false (nat_lit 2559) (ec85815_5526_1_3221 P C f)

omit hf hc in
theorem ec85815_5526_1_3231 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1707 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1693 ec85815_5526_1_1707) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1693 ec85815_5526_1_1707 Bool.false Bool.false (ec85815_5526_1_3225 P C f)

omit hf hc in
theorem ec85815_5526_1_3233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_5526_1_70 ec85815_5526_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1492 ec85815_5526_1_1207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2401 P C f (ec85815_5526_1_3139 P C f)

omit hf hc in
theorem ec85815_5526_1_3234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1492 ec85815_5526_1_1207) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3233 P C f ec85815_5526_1_199

omit hf hc in
theorem ec85815_5526_1_3236 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_5526_1_594 ec85815_5526_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1167 ec85815_5526_1_1489) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3194 P C f (ec85815_5526_1_2201 P C f)

omit hf hc in
theorem ec85815_5526_1_3238 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1167 ec85815_5526_1_1489) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3236 P C f ec85815_5526_1_911

omit hf hc in
theorem ec85815_5526_1_3242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_5526_1_79 ec85815_5526_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1480 ec85815_5526_1_1192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2400 P C f (ec85815_5526_1_3155 P C f)

omit hf hc in
theorem ec85815_5526_1_3243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1480 ec85815_5526_1_1192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3242 P C f ec85815_5526_1_21

omit hf hc in
theorem ec85815_5526_1_3245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2264924159999)) ec85815_5526_1_1677) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1677 Bool.false (nat_lit 2264924159999) (ec85815_5526_1_3234 P C f)

omit hf hc in
theorem ec85815_5526_1_3247 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2264924159999)) ec85815_5526_1_1661) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1661 Bool.false (nat_lit 2264924159999) (ec85815_5526_1_3238 P C f)

omit hf hc in
theorem ec85815_5526_1_3253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 7549747199)) ec85815_5526_1_1665) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1665 Bool.false (nat_lit 7549747199) (ec85815_5526_1_3243 P C f)

omit hf hc in
theorem ec85815_5526_1_3255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1751 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1679 ec85815_5526_1_1751) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1679 ec85815_5526_1_1751 Bool.false Bool.false (ec85815_5526_1_3245 P C f)

omit hf hc in
theorem ec85815_5526_1_3256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE ec85815_5526_1_546 ec85815_5526_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1193 ec85815_5526_1_1493) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3195 P C f (ec85815_5526_1_2331 P C f)

omit hf hc in
theorem ec85815_5526_1_3257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1193 ec85815_5526_1_1493) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3256 P C f ec85815_5526_1_381

omit hf hc in
theorem ec85815_5526_1_3259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 53054668769)) ec85815_5526_1_1672) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1672 Bool.false (nat_lit 53054668769) (ec85815_5526_1_3257 P C f)

omit hf hc in
theorem ec85815_5526_1_3260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_691 P) (ec85815_5526_1_78 P))) (Nat.add ec85815_5526_1_1345 ec85815_5526_1_1367) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3008 P C f (ec85815_5526_1_2975 P C f)

omit hf hc in
theorem ec85815_5526_1_3261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_5526_1_144 ec85815_5526_1_70)) (Nat.add ec85815_5526_1_1463 ec85815_5526_1_1208) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2611 P C f (ec85815_5526_1_3140 P C f)

omit hf hc in
theorem ec85815_5526_1_3262 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1669 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1678 ec85815_5526_1_1669) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1678 ec85815_5526_1_1669 Bool.false Bool.false (ec85815_5526_1_3259 P C f)

omit hf hc in
theorem ec85815_5526_1_3263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_783 P) ec85815_5526_1_1280 → @Eq.{1} Real (ec85815_5526_1_783 P) (ec85815_5526_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1670 ec85815_5526_1_1280) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_733 P) (ec85815_5526_1_783 P) ec85815_5526_1_1670 ec85815_5526_1_1280 (ec85815_5526_1_3260 P C f)

omit hf hc in
theorem ec85815_5526_1_3267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_65 ec85815_5526_1_1170 → @Eq.{1} Real ec85815_5526_1_65 ec85815_5526_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1662 ec85815_5526_1_1170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f ec85815_5526_1_361 ec85815_5526_1_65 ec85815_5526_1_1662 ec85815_5526_1_1170 (ec85815_5526_1_3261 P C f)

omit hf hc in
theorem ec85815_5526_1_3272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_647 P) (ec85815_5526_1_118 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1434 ec85815_5526_1_1228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2668 P C f (ec85815_5526_1_3142 P C f)

omit hf hc in
theorem ec85815_5526_1_3273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1434 ec85815_5526_1_1228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3272 P C f (ec85815_5526_1_1253 P)

omit hf hc in
theorem ec85815_5526_1_3277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1659) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1659 Bool.false (nat_lit 2559) (ec85815_5526_1_3273 P C f)

omit hf hc in
theorem ec85815_5526_1_3286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LE.le.{0} Real Real.instLE (ec85815_5526_1_529 P) (ec85815_5526_1_72 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1225 ec85815_5526_1_1407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3133 P C f (ec85815_5526_1_2828 P C f)

omit hf hc in
theorem ec85815_5526_1_3289 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1225 ec85815_5526_1_1407) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3286 P C f (ec85815_5526_1_2043 P)

omit hf hc in
theorem ec85815_5526_1_3295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_633 P) (ec85815_5526_1_91 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1229 ec85815_5526_1_1415) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3166 P C f (ec85815_5526_1_2784 P C f)

omit hf hc in
theorem ec85815_5526_1_3296 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1229 ec85815_5526_1_1415) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3295 P C f (ec85815_5526_1_1252 P)

omit hf hc in
theorem ec85815_5526_1_3297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 7549747199)) ec85815_5526_1_1637) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1637 Bool.false (nat_lit 7549747199) (ec85815_5526_1_3289 P C f)

omit hf hc in
theorem ec85815_5526_1_3300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1643) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1643 Bool.false (nat_lit 2559) (ec85815_5526_1_3296 P C f)

omit hf hc in
theorem ec85815_5526_1_3302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1720 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1651 ec85815_5526_1_1720) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1651 ec85815_5526_1_1720 Bool.false Bool.false (ec85815_5526_1_3300 P C f)

omit hf hc in
theorem ec85815_5526_1_3304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1679 ec85815_5526_1_1751) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3255 P C f (ec85815_5526_1_2557 P C f)

omit hf hc in
theorem ec85815_5526_1_3311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1835 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1858 ec85815_5526_1_1835) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1858 ec85815_5526_1_1835 Bool.false Bool.false (ec85815_5526_1_3304 P C f)

omit hf hc in
theorem ec85815_5526_1_3354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_797 P) (ec85815_5526_1_738 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1325 ec85815_5526_1_1681) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3044 P C f (ec85815_5526_1_3240 P C f)

omit hf hc in
theorem ec85815_5526_1_3355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1325 ec85815_5526_1_1681) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3354 P C f (ec85815_5526_1_1587 P)

omit hf hc in
theorem ec85815_5526_1_3357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1785) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1785 Bool.false (nat_lit 2559) (ec85815_5526_1_3355 P C f)

omit hf hc in
theorem ec85815_5526_1_3367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_783 P) (ec85815_5526_1_733 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1670 ec85815_5526_1_1280) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3263 P C f (ec85815_5526_1_3080 P C f)

omit hf hc in
theorem ec85815_5526_1_3368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1670 ec85815_5526_1_1280) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3367 P C f (ec85815_5526_1_1586 P)

omit hf hc in
theorem ec85815_5526_1_3372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1777) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1777 Bool.false (nat_lit 2559) (ec85815_5526_1_3368 P C f)

omit hf hc in
theorem ec85815_5526_1_3374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1693 ec85815_5526_1_1707) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3231 P C f (ec85815_5526_1_3144 P C f)

omit hf hc in
theorem ec85815_5526_1_3378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1788 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1780 ec85815_5526_1_1788) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1780 ec85815_5526_1_1788 Bool.false Bool.false (ec85815_5526_1_3372 P C f)

omit hf hc in
theorem ec85815_5526_1_3379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1844 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1847 ec85815_5526_1_1844) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1847 ec85815_5526_1_1844 Bool.false Bool.false (ec85815_5526_1_3374 P C f)

omit hf hc in
theorem ec85815_5526_1_3388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1651 ec85815_5526_1_1720) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3302 P C f (ec85815_5526_1_3076 P C f)

omit hf hc in
theorem ec85815_5526_1_3389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_5526_1_65 ec85815_5526_1_361 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1662 ec85815_5526_1_1170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3267 P C f (ec85815_5526_1_3176 P C f)

omit hf hc in
theorem ec85815_5526_1_3390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1662 ec85815_5526_1_1170) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3389 P C f ec85815_5526_1_370

omit hf hc in
theorem ec85815_5526_1_3391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2264924159999)) ec85815_5526_1_1754) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1754 Bool.false (nat_lit 2264924159999) (ec85815_5526_1_3390 P C f)

omit hf hc in
theorem ec85815_5526_1_3392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1674 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1756 ec85815_5526_1_1674) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1756 ec85815_5526_1_1674 Bool.false Bool.false (ec85815_5526_1_3391 P C f)

omit hf hc in
theorem ec85815_5526_1_3394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1815 ec85815_5526_1_1663) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3197 P C f (ec85815_5526_1_3277 P C f)

omit hf hc in
theorem ec85815_5526_1_3397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1910 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1882 ec85815_5526_1_1910) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1882 ec85815_5526_1_1910 Bool.false Bool.false (ec85815_5526_1_3394 P C f)

omit hf hc in
theorem ec85815_5526_1_3402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1678 ec85815_5526_1_1669) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3262 P C f (ec85815_5526_1_3247 P C f)

omit hf hc in
theorem ec85815_5526_1_3403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1861 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1834 ec85815_5526_1_1861) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1834 ec85815_5526_1_1861 Bool.false Bool.false (ec85815_5526_1_3402 P C f)

omit hf hc in
theorem ec85815_5526_1_3404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1692 ec85815_5526_1_1646) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3206 P C f (ec85815_5526_1_3297 P C f)

omit hf hc in
theorem ec85815_5526_1_3424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1756 ec85815_5526_1_1674) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3392 P C f (ec85815_5526_1_3253 P C f)

omit hf hc in
theorem ec85815_5526_1_3429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1780 ec85815_5526_1_1788) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3378 P C f (ec85815_5526_1_3357 P C f)

omit hf hc in
theorem ec85815_5526_1_3431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1858 ec85815_5526_1_1835) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3311 P C f (ec85815_5526_1_3404 P C f)

omit hf hc in
theorem ec85815_5526_1_3432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1853 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1891 ec85815_5526_1_1853) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1891 ec85815_5526_1_1853 Bool.false Bool.true (ec85815_5526_1_3429 P C f)

omit hf hc in
theorem ec85815_5526_1_3434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1847 ec85815_5526_1_1844) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3379 P C f (ec85815_5526_1_3388 P C f)

omit hf hc in
theorem ec85815_5526_1_3435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2020 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1949 ec85815_5526_1_2020) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1949 ec85815_5526_1_2020 Bool.false Bool.false (ec85815_5526_1_3434 P C f)

omit hf hc in
theorem ec85815_5526_1_3439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1834 ec85815_5526_1_1861) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3403 P C f (ec85815_5526_1_3424 P C f)

omit hf hc in
theorem ec85815_5526_1_3441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1951 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1956 ec85815_5526_1_1951) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1956 ec85815_5526_1_1951 Bool.false Bool.false (ec85815_5526_1_3439 P C f)

omit hf hc in
theorem ec85815_5526_1_3452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1956 ec85815_5526_1_1951) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3441 P C f (ec85815_5526_1_3431 P C f)

omit hf hc in
theorem ec85815_5526_1_3453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_2103 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_2075 ec85815_5526_1_2103) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_2075 ec85815_5526_1_2103 Bool.false Bool.true (ec85815_5526_1_3452 P C f)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

attribute [local instance] s_ne_zero

@[reducible] noncomputable def ec82752_1634_1_441 :
    Nat :=
  ec82752_1634_1_372 ec82752_1634_1_85

@[reducible] noncomputable def ec82752_1634_1_455 :
    Nat :=
  ec82752_1634_1_372 ec82752_1634_1_139

@[reducible] noncomputable def ec82752_1634_1_457 :
    Nat :=
  Nat.mul (nat_lit 4) ec82752_1634_1_441

@[reducible] noncomputable def ec82752_1634_1_485 :
    Nat :=
  ec82752_1634_1_369 ec82752_1634_1_196

@[reducible] noncomputable def ec82752_1634_1_830 :
    Nat :=
  Nat.add ec82752_1634_1_457 ec82752_1634_1_485

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

lemma costBound_pos (u : ℝ) : 0 < costBound P u := exp_pos _

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


