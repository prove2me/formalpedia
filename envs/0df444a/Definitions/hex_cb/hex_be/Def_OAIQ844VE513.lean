-- Prove2me | Definitions.hex_cb.hex_be.Def_OAIQ844VE513
-- name    : OAIQ844VE513
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:10:54.828772+00:00
-- url     : https://prove2.me/theorems/cbbebbdc-e433-537b-a44c-0fd9785eb0d6
-- title:
--   Definitions bundle OAIQ844VE513 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 84 declarations of OpenAI's Lean: 24 definitions and 60 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_300`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_336`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_351`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_390`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_393`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_412`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_417`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_420`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_433`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_445`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_451`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_460`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_461`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_464`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_465`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_480`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_495`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_640`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_678`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_692`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_714`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_908`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_912`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE502`, `OAIQ844VE504`, `OAIQ844VE505`, `OAIQ844VE506` and `OAIQ844VE507` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE519`.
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
import Definitions.hex_19.hex_fd.Def_OAIQ844VE502
import Definitions.hex_46.hex_78.Def_OAIQ844VE504
import Definitions.hex_f8.hex_43.Def_OAIQ844VE505
import Definitions.hex_a0.hex_09.Def_OAIQ844VE506
import Definitions.hex_fa.hex_3a.Def_OAIQ844VE507

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_4452_1_1578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_650 ec85815_4452_1_615) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1577 P m t D OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hf hc in
theorem ec85815_4452_1_1586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 131071)) ec85815_4452_1_928) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_928 Bool.true (nat_lit 131071) (ec85815_4452_1_1578 P m t D)

omit hf hc in
theorem ec85815_4452_1_1589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_967 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_940 ec85815_4452_1_967) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_940 ec85815_4452_1_967 Bool.true Bool.false (ec85815_4452_1_1586 P m t D)

omit hf hc in
theorem ec85815_4452_1_1657 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_940 ec85815_4452_1_967) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1589 P m t D (ec85815_4452_1_1557 P m t D)

omit hf hc in
theorem ec85815_4452_1_1706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_641 ec85815_4452_1_1125) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1510 P m t D (ec85815_4452_1_1657 P m t D)

omit hf hc in
theorem ec85815_4452_1_1712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_1282 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1170 ec85815_4452_1_1282) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_1170 ec85815_4452_1_1282 Bool.true Bool.true (ec85815_4452_1_1706 P m t D)

omit hf hc in
theorem ec85815_4452_1_1717 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2213444)) (ec85815_4452_1_1715 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_4452_1_111)) (Nat.mul (nat_lit 69) ec85815_4452_1_836) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1383 P C f m ν t D ec85815_4452_1_111 ec85815_4452_1_836 (nat_lit 69) (ec85815_4452_1_1717 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_474 ec85815_4452_1_866 → @LT.lt.{0} Real Real.instLT ec85815_4452_1_197 ec85815_4452_1_474 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_856 ec85815_4452_1_866) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1377 P C f m ν t D ec85815_4452_1_197 ec85815_4452_1_474 ec85815_4452_1_856 ec85815_4452_1_866 (ec85815_4452_1_1722 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1787 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT ec85815_4452_1_197 ec85815_4452_1_474 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_856 ec85815_4452_1_866) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1727 P C f m ν t D (ec85815_4452_1_1719 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_856 ec85815_4452_1_866) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1787 P C f m ν t D OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_4452_1_1789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 168)) ec85815_4452_1_1086) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1086 Bool.true (nat_lit 168) (ec85815_4452_1_1788 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1808 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_877 ec85815_4452_1_1088) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1729 P C f m ν t D (ec85815_4452_1_1789 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1141 ec85815_4452_1_1168) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1763 P C f m ν hf hc t D (ec85815_4452_1_1808 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1314 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1267 ec85815_4452_1_1314) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1267 ec85815_4452_1_1314 Bool.true Bool.false (ec85815_4452_1_1811 P C f m ν hf hc t D)

omit hf hc in
theorem ec85815_4452_1_1818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1267 ec85815_4452_1_1314) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1812 P C f m ν hf hc t D (ec85815_4452_1_1810 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1365 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1349 ec85815_4452_1_1365) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1349 ec85815_4452_1_1365 Bool.true Bool.false (ec85815_4452_1_1818 P C f m ν hf hc t D)

omit hf hc in
theorem ec85815_4452_1_1822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1349 ec85815_4452_1_1365) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1819 P C f m ν hf hc t D (ec85815_4452_1_1814 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1823 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1401 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1393 ec85815_4452_1_1401) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1393 ec85815_4452_1_1401 Bool.true Bool.true (ec85815_4452_1_1822 P C f m ν hf hc t D)

omit hf hc in
theorem ec85815_4452_1_1849 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D) → Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (ec85815_4452_1_530 D)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D)) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (ec85815_4452_1_530 D))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 726801716504156333752000) ec85815_4452_1_477 (ec85815_4452_1_1281 P m t D) (Nat.add ec85815_4452_1_1298 ec85815_4452_1_1311) (ec85815_4452_1_1845 P m t D ec85815_4452_1_1298 ec85815_4452_1_1311 Bool.true Bool.true (ec85815_4452_1_1616 P C f m ν hf hc t D (ec85815_4452_1_1845 P m t D ec85815_4452_1_946 ec85815_4452_1_1115 Bool.false Bool.true (ec85815_4452_1_1840 P m t D ec85815_4452_1_932 Bool.false (nat_lit 9849) (ec85815_4452_1_1841 P m t D (ec85815_4452_1_443 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_631 ec85815_4452_1_653 (ec85815_4452_1_1838 P m t D ec85815_4452_1_317 (ec85815_4452_1_443 P) (ec85815_4452_1_1112 m t D) (ec85815_4452_1_1408 P m t D)) (ec85815_4452_1_1844 P m t D) (ec85815_4452_1_48 P))) (ec85815_4452_1_1845 P m t D ec85815_4452_1_981 ec85815_4452_1_875 Bool.false Bool.true (ec85815_4452_1_1840 P m t D ec85815_4452_1_969 Bool.false (nat_lit 99) (ec85815_4452_1_1841 P m t D (ec85815_4452_1_539 P) D ec85815_4452_1_677 ec85815_4452_1_691 (ec85815_4452_1_1838 P m t D ec85815_4452_1_382 (ec85815_4452_1_539 P) (ec85815_4452_1_1173 P m t D) (ec85815_4452_1_1395 P m t D)) (ec85815_4452_1_1287 P m t D ec85815_4452_1_409 D (ec85815_4452_1_1202 P m t D) (ec85815_4452_1_1391 P m t D)) h)) (ec85815_4452_1_1840 P m t D ec85815_4452_1_851 Bool.true (nat_lit 49) (ec85815_4452_1_1486 P m t D (ec85815_4452_1_1847 m t D h_1)))))) (ec85815_4452_1_1587 P m t D (ec85815_4452_1_1845 P m t D ec85815_4452_1_994 ec85815_4452_1_1144 Bool.false Bool.true (ec85815_4452_1_1840 P m t D ec85815_4452_1_987 Bool.false (nat_lit 49) (ec85815_4452_1_1296 P m t D (ec85815_4452_1_542 P) (ec85815_4452_1_58 P) ec85815_4452_1_735 ec85815_4452_1_664 (ec85815_4452_1_1838 P m t D ec85815_4452_1_452 (ec85815_4452_1_542 P) (ec85815_4452_1_1240 P m t D) (ec85815_4452_1_1286 P m t D)) (ec85815_4452_1_1292 P m t D (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_653 (nat_lit 3) (ec85815_4452_1_1844 P m t D)) (ec85815_4452_1_871 P))) (ec85815_4452_1_1667 P m t D (ec85815_4452_1_1840 P m t D ec85815_4452_1_1029 Bool.false (nat_lit 49) (ec85815_4452_1_1535 P m t D (ec85815_4452_1_1824 m t (ec85815_4452_1_57 m) (ec85815_4452_1_1825 m t) (ec85815_4452_1_1472 P m t D (ec85815_4452_1_1834 P m t D ec85815_4452_1_1332 ec85815_4452_1_1348 Bool.true Bool.true (ec85815_4452_1_1712 P m t D (ec85815_4452_1_1834 P m t D ec85815_4452_1_1177 ec85815_4452_1_1130 Bool.true Bool.false (ec85815_4452_1_1529 P m t D h (ec85815_4452_1_1837 P m t D ec85815_4452_1_1051 Bool.true (nat_lit 13107199) (ec85815_4452_1_1322 P m t D (ec85815_4452_1_530 D) (ec85815_4452_1_1826 m t) ec85815_4452_1_790 ec85815_4452_1_806 (ec85815_4452_1_1318 P m t D ec85815_4452_1_451 (ec85815_4452_1_530 D) (ec85815_4452_1_1222 P m t D) (ec85815_4452_1_1405 P m t D)) (ec85815_4452_1_1321 P m t D ec85815_4452_1_496 (ec85815_4452_1_1826 m t) (ec85815_4452_1_1284 P m t D) (ec85815_4452_1_1388 P m t D)) (ec85815_4452_1_1847 m t D h_1)))) (ec85815_4452_1_1653 P m t D))) (ec85815_4452_1_1677 P m t D (ec85815_4452_1_1771 P m t D (ec85815_4452_1_1834 P m t D ec85815_4452_1_1050 ec85815_4452_1_1107 Bool.true Bool.false (ec85815_4452_1_1837 P m t D ec85815_4452_1_1043 Bool.true (nat_lit 24) (ec85815_4452_1_1460 P m t D (ec85815_4452_1_1848 P m t D h ht h_1))) (ec85815_4452_1_1837 P m t D ec85815_4452_1_1105 Bool.false (nat_lit 13107199) (ec85815_4452_1_1574 P m t D (ec85815_4452_1_79 (nat_lit 1) (ec85815_4452_1_1827 m t) (ec85815_4452_1_569 m) (ec85815_4452_1_1825 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 967140655691703339871371312) ec85815_4452_1_456 (ec85815_4452_1_1263 P m t D) (Nat.add ec85815_4452_1_1237 ec85815_4452_1_1299) (ec85815_4452_1_1827 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_4452_1_569 m)) ec85815_4452_1_529 (Nat.mul (nat_lit 2) ec85815_4452_1_689) (ec85815_4452_1_1830 P m t D) (ec85815_4452_1_1828 P m t D (ec85815_4452_1_569 m) ec85815_4452_1_689 (nat_lit 2) (ec85815_4452_1_1831 P m t D ec85815_4452_1_418 (ec85815_4452_1_569 m) (ec85815_4452_1_1229 P m t D) (ec85815_4452_1_1269 P m t D))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec85815_4452_1_1842 P m t D ec85815_4452_1_1237 ec85815_4452_1_1299 Bool.true Bool.true (ec85815_4452_1_1530 P m t D (ec85815_4452_1_1842 P m t D ec85815_4452_1_945 ec85815_4452_1_1101 Bool.false Bool.true (ec85815_4452_1_1832 P m t D ec85815_4452_1_934 Bool.false (nat_lit 131071) (ec85815_4452_1_1276 P m t D (ec85815_4452_1_539 P) D ec85815_4452_1_628 ec85815_4452_1_655 (ec85815_4452_1_1831 P m t D ec85815_4452_1_341 (ec85815_4452_1_539 P) (ec85815_4452_1_1836 P m t D) (ec85815_4452_1_1829 P m t D)) (ec85815_4452_1_1839 P m t D ec85815_4452_1_396 D (ec85815_4452_1_1204 P m t D) (ec85815_4452_1_1390 P m t D)) h)) (ec85815_4452_1_1842 P m t D ec85815_4452_1_844 ec85815_4452_1_938 Bool.true Bool.false (ec85815_4452_1_1832 P m t D ec85815_4452_1_805 Bool.true (nat_lit 65535) (ec85815_4452_1_1451 P m t D (ec85815_4452_1_1847 m t D h_1))) (ec85815_4452_1_1832 P m t D ec85815_4452_1_921 Bool.false (nat_lit 131071) (ec85815_4452_1_1278 P m t D (ec85815_4452_1_49 P) (ec85815_4452_1_539 P) ec85815_4452_1_634 ec85815_4452_1_632 (ec85815_4452_1_1828 P m t D (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_611 (nat_lit 100) (ec85815_4452_1_1831 P m t D ec85815_4452_1_322 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1163 P m t D) (ec85815_4452_1_1399 P m t D))) (ec85815_4452_1_1839 P m t D ec85815_4452_1_341 (ec85815_4452_1_539 P) (ec85815_4452_1_1836 P m t D) (ec85815_4452_1_1829 P m t D)) (ec85815_4452_1_865 P)))))) (ec85815_4452_1_1556 P m t D (ec85815_4452_1_1599 P m t D (ec85815_4452_1_1663 P m t D (ec85815_4452_1_1280 P m t D (ec85815_4452_1_278 t) (ec85815_4452_1_1827 m t) ec85815_4452_1_703 ec85815_4452_1_529 (ec85815_4452_1_1828 P m t D (ec85815_4452_1_207 t) ec85815_4452_1_669 (nat_lit 4) (ec85815_4452_1_1831 P m t D ec85815_4452_1_411 (ec85815_4452_1_207 t) (ec85815_4452_1_1218 P m t D) (ec85815_4452_1_1355 P m t D))) (ec85815_4452_1_1830 P m t D) (ec85815_4452_1_1848 P m t D h ht h_1)))))))))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_4452_1_1850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D) → @LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (ec85815_4452_1_530 D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D)) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (ec85815_4452_1_530 D)) (ec85815_4452_1_1849 P C f m ν hf hc t D h ht)

omit hf hc in
theorem ec85815_4452_1_1851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_4452_1_763 m t) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_763 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_4452_1_530 D)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4452_1_763 m t) (ec85815_4452_1_530 D) (ec85815_4452_1_1850 P C f m ν hf hc t D h ht)

omit hf hc in
theorem ec85815_4452_1_1876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D) → Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_1015 m ν t) (ec85815_4452_1_907 P C f D)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D)) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_1015 m ν t) (ec85815_4452_1_907 P C f D))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) (Nat.add ec85815_4452_1_1393 ec85815_4452_1_1401) (ec85815_4452_1_1823 P C f m ν hf hc t D (ec85815_4452_1_1821 P C f m ν hf t D h (ec85815_4452_1_1872 P C f m ν t D ec85815_4452_1_1333 ec85815_4452_1_1353 Bool.true Bool.false (ec85815_4452_1_1793 P C f m ν hf t D (ec85815_4452_1_1768 P C f m ν hf hc t D (ec85815_4452_1_1871 P C f m ν t D ec85815_4452_1_1124 Bool.true (nat_lit 12799) (ec85815_4452_1_1775 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec85815_4452_1_1865 P C f D) (ec85815_4452_1_1859 m ν t) (ec85815_4452_1_1873 P C f m ν t D h_1) (ec85815_4452_1_1437 P C f hf D h)))))) (ec85815_4452_1_1872 P C f m ν t D ec85815_4452_1_1331 ec85815_4452_1_1304 Bool.false Bool.false (ec85815_4452_1_1872 P C f m ν t D ec85815_4452_1_1212 ec85815_4452_1_1235 Bool.false Bool.false (ec85815_4452_1_1871 P C f m ν t D ec85815_4452_1_1208 Bool.false (nat_lit 12799) (ec85815_4452_1_1786 P C f m ν t D ((ec85815_4452_1_1860 m ν t).2.2.2.2.1 (ec85815_4452_1_1874 P C f m ν hf t D h h_1)))) (ec85815_4452_1_1724 P C f m ν hf hc t D)) (ec85815_4452_1_1872 P C f m ν t D ec85815_4452_1_1117 ec85815_4452_1_1226 Bool.false Bool.false (ec85815_4452_1_1871 P C f m ν t D ec85815_4452_1_1116 Bool.false (nat_lit 12799) (ec85815_4452_1_1780 P C f m ν t D (ec85815_4452_1_1851 P C f m ν hf hc t D h ht (ec85815_4452_1_1875 P C f m ν hf t D h h_1)))) (ec85815_4452_1_1871 P C f m ν t D ec85815_4452_1_1225 Bool.false (nat_lit 12799) (ec85815_4452_1_1778 P C f m ν t D ((ec85815_4452_1_1856 m ν).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_4452_1_1855 m ν) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4452_1_1855 m ν) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_4452_1_1859 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4452_1_1855 m ν) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_1853 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4452_1_1859 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_4452_1_1860 m ν t).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_4452_1_1853 m t) (ec85815_4452_1_1875 P C f m ν hf t D h h_1))) (ec85815_4452_1_1874 P C f m ν hf t D h h_1))))))))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma price_bound (t : ℤ) {D : ℝ} (h : 100 * P.X ≤ D) (ht : |(t : ℝ)| ≤ exp D) :
    price m ν t ≤ 1000 / f ^ 5 * C.q * D := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec85815_4452_1_1015 m ν t) (ec85815_4452_1_907 P C f D)) (ec85815_4452_1_1876 P C f m ν hf hc t D h ht))

omit hf hc in
theorem ec85815_5235_1_274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_85) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_85 (ec85815_5235_1_82 P) (ec85815_5235_1_239 P m i) (ec85815_5235_1_271 P m i)

omit hf hc in
theorem ec85815_5235_1_275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_10 P)) ec85815_5235_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_82 P) (ec85815_5235_1_10 P))) (Nat.add ec85815_5235_1_152 ec85815_5235_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_254 P m i (ec85815_5235_1_82 P) (ec85815_5235_1_10 P) ec85815_5235_1_152 ec85815_5235_1_155 (ec85815_5235_1_274 P m i)

omit hf hc in
theorem ec85815_5235_1_276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_83 (ec85815_5235_1_90 P) (ec85815_5235_1_237 P m i) (ec85815_5235_1_272 P m i)

omit hf hc in
theorem ec85815_5235_1_309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_82 P) (ec85815_5235_1_10 P))) (Nat.add ec85815_5235_1_152 ec85815_5235_1_155) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_275 P m i (ec85815_5235_1_250 P m i ec85815_5235_1_86 (ec85815_5235_1_10 P) (ec85815_5235_1_240 P m i) (ec85815_5235_1_270 P m i))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_298 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_257

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_300 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_257

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_336 :
    Nat :=
  ec85815_5526_1_300 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_351 :
    Nat :=
  ec85815_5526_1_298 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_390 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_351

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_393 :
    Nat :=
  Nat.mul (nat_lit 2110567) ec85815_5526_1_336

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_412 :
    Nat :=
  ec85815_5526_1_300 ec85815_5526_1_52

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_417 :
    Nat :=
  ec85815_5526_1_298 ec85815_5526_1_52

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_420 :
    Nat :=
  Nat.mul (nat_lit 7) ec85815_5526_1_351

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_433 :
    Nat :=
  Nat.add ec85815_5526_1_412 (nat_lit 0)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_445 :
    Nat :=
  ec85815_5526_1_298 ec85815_5526_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_451 :
    Nat :=
  ec85815_5526_1_300 ec85815_5526_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_460 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20876293)) ec85815_5526_1_390

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_461 :
    Nat :=
  Nat.mul (nat_lit 64) ec85815_5526_1_445

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_464 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_5526_1_451

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_465 :
    Nat :=
  ec85815_5526_1_298 ec85815_5526_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_480 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5119)) ec85815_5526_1_433

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_495 :
    Nat :=
  Nat.mul (nat_lit 512) ec85815_5526_1_465

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_640 :
    Nat :=
  Nat.add ec85815_5526_1_464 ec85815_5526_1_420

omit hf hc in
theorem ec85815_5526_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_5526_1_644 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_5526_1_644 P))) (ec85815_5526_1_644 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_5526_1_644 P)

omit hf hc in
theorem ec85815_5526_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_5526_1_650 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_5526_1_650 P))) (ec85815_5526_1_650 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_5526_1_650 P)

omit hf hc in
theorem ec85815_5526_1_665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_5526_1_647 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_5526_1_647 P))) (ec85815_5526_1_647 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_5526_1_647 P)

omit hf hc in
theorem ec85815_5526_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_5526_1_647 P))) (ec85815_5526_1_647 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_665 P).2

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_678 :
    Nat :=
  Nat.add ec85815_5526_1_393 ec85815_5526_1_495

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_692 :
    Nat :=
  ec85815_5526_1_41 ec85815_5526_1_640

omit hf hc in
theorem ec85815_5526_1_693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_511 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_511 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_5526_1_511 P)).2.1 (ec85815_5526_1_368 P)

omit hf hc in
theorem ec85815_5526_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_656 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_656 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5526_1_656 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5526_1_656 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_656 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_656 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_656 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_656 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_656 P) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_656 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_656 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_656 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_714 :
    Nat :=
  ec85815_5526_1_11 ec85815_5526_1_678

omit hf hc in
theorem ec85815_5526_1_715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_653 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_653 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5526_1_653 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5526_1_653 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_653 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_653 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_653 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_653 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_653 P) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_653 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_653 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_653 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5526_1_653 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
theorem ec85815_5526_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_658 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_145 P C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_658 P) → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_145 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5526_1_658 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_145 P C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5526_1_658 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_145 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_658 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_145 P C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_658 P) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_145 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_658 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_145 P C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_658 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_145 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_658 P) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_658 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_145 P C) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_145 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_658 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_145 P C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_658 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_145 P C)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5526_1_658 P) (ec85815_5526_1_145 P C)

omit hf hc in
theorem ec85815_5526_1_805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_792 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_792 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_792 P)

omit hf hc in
theorem ec85815_5526_1_810 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_792 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_792 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_792 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_908 :
    Nat :=
  Nat.add ec85815_5526_1_480 ec85815_5526_1_692

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_912 :
    Nat :=
  Nat.add ec85815_5526_1_714 ec85815_5526_1_460

omit hf hc in
theorem ec85815_5526_1_933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (y : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec85815_5526_1_914 P C) y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C) y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec85815_5526_1_914 P C)

omit hf hc in
theorem ec85815_5526_1_943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (y : Real), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_914 P C) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_914 P C) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_914 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec85815_5526_1_914 P C)

omit hf hc in
theorem ec85815_5526_1_949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (c : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_914 P C) → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_914 P C) c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_914 P C)

omit hf hc in
theorem ec85815_5526_1_973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec85815_5526_1_86 (ec85815_5526_1_879 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076416004) ec85815_5526_1_86 (ec85815_5526_1_879 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_86 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076416004) ec85815_5526_1_86 (ec85815_5526_1_879 P)

omit hf hc in
theorem ec85815_5526_1_978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076416004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076416004) ec85815_5526_1_86 (ec85815_5526_1_879 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076416004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076416004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076416004) ec85815_5526_1_86 (ec85815_5526_1_879 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_86 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076416004) ec85815_5526_1_86 (ec85815_5526_1_879 P)

omit hf hc in
theorem ec85815_5526_1_993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_974 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_974 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_974 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_974 P)

omit hf hc in
theorem ec85815_5526_1_1041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_5526_1_606 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5526_1_606 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5526_1_487 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000)))

omit hf hc in
theorem ec85815_5526_1_1252 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_5526_1_633 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 350) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5526_1_633 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 350) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5526_1_527 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 350) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec85815_5526_1_491 Bool.false (nat_lit 350) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 350))))

omit hf hc in
theorem ec85815_5526_1_1253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec85815_5526_1_647 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 360) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec85815_5526_1_647 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5526_1_534 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec85815_5526_1_492 Bool.false (nat_lit 360) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 360))))

omit hf hc in
theorem ec85815_5526_1_1350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P)

omit hf hc in
theorem ec85815_5526_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_257 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P)

omit hf hc in
theorem ec85815_5526_1_1354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 85774360) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 85774360) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 85774360) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_257 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P)

omit hf hc in
theorem ec85815_5526_1_1363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1351 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1351 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_1351 P)

omit hf hc in
theorem ec85815_5526_1_1364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_1351 P)

omit hf hc in
theorem ec85815_5526_1_1369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1351 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1351 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_1351 P)

omit hf hc in
theorem ec85815_5526_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1351 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1351 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_1351 P)

omit hf hc in
theorem ec85815_5526_1_1377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_1351 P)

omit hf hc in
theorem ec85815_5526_1_1494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_67 m) (ec85815_5526_1_63 ν)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ (ec85815_5526_1_294 m ν).1 (ec85815_5526_1_297 (ec85815_5526_1_67 m) ec85815_5526_1_677 (ec85815_5526_1_124 m (ec85815_5526_1_201 P C f m ν hf hc).1).1) (ec85815_5526_1_297 (ec85815_5526_1_63 ν) ec85815_5526_1_677 (ec85815_5526_1_124 ν (ec85815_5526_1_201 P C f m ν hf hc).2.1).1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec27420_3653_1_347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_143 ec27420_3653_1_134) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_346 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec27420_3653_1_0 P) ec27420_3653_1_20 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hy in
theorem ec27420_3653_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.mul (Nat.succ (nat_lit 327679)) ec27420_3653_1_179) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_235 P ec27420_3653_1_179 Bool.false (nat_lit 327679) (ec27420_3653_1_347 P)

omit hy in
theorem ec27420_3653_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_180 ec27420_3653_1_190) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_180 ec27420_3653_1_190 Bool.false Bool.false (ec27420_3653_1_349 P)

omit hy in
theorem ec27420_3653_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_180 ec27420_3653_1_190) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_350 P (ec27420_3653_1_307 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


