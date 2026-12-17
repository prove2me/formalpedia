-- Prove2me | Definitions.hex_f8.hex_43.Def_OAIQ844VE505
-- name    : OAIQ844VE505
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:20:28.476176+00:00
-- url     : https://prove2.me/theorems/f843af90-fc04-5fe3-915c-1b7a3594ba48
-- title:
--   Definitions bundle OAIQ844VE505 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 210 declarations of OpenAI's Lean: 130 definitions and 80 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_115`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_117`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_120`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_124`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_130`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_134`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_139`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5235_1_141` and 90 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE496`, `OAIQ844VE498` and `OAIQ844VE499` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE513`, `OAIQ844VE514` and `OAIQ844VE515`.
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
import Definitions.hex_12.hex_52.Def_OAIQ844VE496
import Definitions.hex_c0.hex_82.Def_OAIQ844VE498
import Definitions.hex_92.hex_c6.Def_OAIQ844VE499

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
theorem ec85815_4452_1_1512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_1236 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1041 ec85815_4452_1_1236) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_1041 ec85815_4452_1_1236 Bool.false Bool.false (ec85815_4452_1_1502 P m t D)

omit hf hc in
theorem ec85815_4452_1_1651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_505 ec85815_4452_1_588) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1247 P m t D ec85815_4452_1_208 (ec85815_4452_1_443 P) ec85815_4452_1_505 ec85815_4452_1_588 (ec85815_4452_1_1249 P m t D ec85815_4452_1_111 ec85815_4452_1_481 (nat_lit 18446744073709551616) (ec85815_4452_1_1245 P m t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 368934881474191032361800)) (ec85815_4452_1_1420 P m t D))) (ec85815_4452_1_1243 P m t D ec85815_4452_1_255 (ec85815_4452_1_443 P) (ec85815_4452_1_1093 m t D) (ec85815_4452_1_1400 P m t D)) (ec85815_4452_1_1622 P)

omit hf hc in
theorem ec85815_4452_1_1652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.mul (Nat.succ (nat_lit 4999)) ec85815_4452_1_827) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1246 P m t D ec85815_4452_1_827 Bool.true (nat_lit 4999) (ec85815_4452_1_1651 P m t D)

omit hf hc in
theorem ec85815_4452_1_1673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1041 ec85815_4452_1_1236) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1512 P m t D (ec85815_4452_1_1626 P m t D)

omit hf hc in
theorem ec85815_4452_1_1677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_1308 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1301 ec85815_4452_1_1308) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_1301 ec85815_4452_1_1308 Bool.false Bool.true (ec85815_4452_1_1673 P m t D)

omit hf hc in
theorem ec85815_4452_1_1682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_929 ec85815_4452_1_864) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1248 P m t D ec85815_4452_1_929 ec85815_4452_1_864 Bool.false Bool.true (ec85815_4452_1_1246 P m t D ec85815_4452_1_915 Bool.false (nat_lit 49) (ec85815_4452_1_1252 P m t D (ec85815_4452_1_11 D) (ec85815_4452_1_530 D) ec85815_4452_1_715 ec85815_4452_1_506 (ec85815_4452_1_1249 P m t D D ec85815_4452_1_690 (nat_lit 2) (ec85815_4452_1_1245 P m t D ec85815_4452_1_428 D (ec85815_4452_1_1223 P m t D) (ec85815_4452_1_1242 P m t D))) (ec85815_4452_1_1243 P m t D ec85815_4452_1_2 (ec85815_4452_1_530 D) ec85815_4452_1_299 (ec85815_4452_1_1413 P m t D)) (ec85815_4452_1_843 D))) (ec85815_4452_1_1652 P m t D)

omit hf hc in
theorem ec85815_4452_1_1693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1241 P m t D) (Nat.add ec85815_4452_1_982 ec85815_4452_1_1100) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1248 P m t D ec85815_4452_1_982 ec85815_4452_1_1100 Bool.false Bool.true (ec85815_4452_1_1246 P m t D ec85815_4452_1_971 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_4452_1_1241 P m t D) (ec85815_4452_1_55 D) D ec85815_4452_1_665 ec85815_4452_1_696 (ec85815_4452_1_1245 P m t D ec85815_4452_1_402 (ec85815_4452_1_55 D) (ec85815_4452_1_1206 P m t D) (ec85815_4452_1_1350 P m t D)) (ec85815_4452_1_1351 P m t D) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false D).2)) (ec85815_4452_1_1682 P m t D)

omit hf hc in
theorem ec85815_4452_1_1699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_603 ec85815_4452_1_652) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1569 P m t D (ec85815_4452_1_1622 P)

omit hf hc in
theorem ec85815_4452_1_1700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.mul (Nat.succ (nat_lit 2621439999)) ec85815_4452_1_924) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1327 P m t D ec85815_4452_1_924 Bool.true (nat_lit 2621439999) (ec85815_4452_1_1699 P m t D)

omit hf hc in
theorem ec85815_4452_1_1767 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1106 ec85815_4452_1_939) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1607 P m t D (ec85815_4452_1_1700 P m t D)

omit hf hc in
theorem ec85815_4452_1_1771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) ec85815_4452_1_1207 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_1184 ec85815_4452_1_1207) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1325 P m t D ec85815_4452_1_1184 ec85815_4452_1_1207 Bool.true Bool.true (ec85815_4452_1_1767 P m t D)

omit hf hc in
theorem ec85815_4452_1_1848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D) → Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (ec85815_4452_1_530 D)) → @LT.lt.{0} Real Real.instLT (ec85815_4452_1_278 t) (ec85815_4452_1_1827 m t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp D)) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec85815_4452_1_744 m t) (ec85815_4452_1_530 D))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_4452_1_1827 m t) (ec85815_4452_1_278 t) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_4452_1_1827 m t) (ec85815_4452_1_278 t)) (ec85815_4452_1_1826 m t) (ec85815_4452_1_617 t) (ec85815_4452_1_1824 m t (ec85815_4452_1_207 t) (ec85815_4452_1_1825 m t)) (ec85815_4452_1_1497 P m t D (ec85815_4452_1_1638 P m t D h ht (ec85815_4452_1_1833 P m t D ec85815_4452_1_1104 ec85815_4452_1_1191 Bool.true Bool.true (ec85815_4452_1_1833 P m t D ec85815_4452_1_837 ec85815_4452_1_947 Bool.true Bool.false (ec85815_4452_1_1846 P m t D ec85815_4452_1_812 Bool.true (nat_lit 49) (ec85815_4452_1_1247 P m t D (ec85815_4452_1_530 D) (ec85815_4452_1_1826 m t) ec85815_4452_1_500 ec85815_4452_1_551 (ec85815_4452_1_1835 P m t D ec85815_4452_1_2 (ec85815_4452_1_530 D) ec85815_4452_1_299 (ec85815_4452_1_1413 P m t D)) (ec85815_4452_1_1843 P m t D ec85815_4452_1_160 (ec85815_4452_1_1826 m t) (ec85815_4452_1_922 D) (ec85815_4452_1_1404 P m t D)) (ec85815_4452_1_1847 m t D h_1))) (ec85815_4452_1_1846 P m t D ec85815_4452_1_931 Bool.false (nat_lit 49) (ec85815_4452_1_1252 P m t D (ec85815_4452_1_49 P) (ec85815_4452_1_539 P) ec85815_4452_1_637 ec85815_4452_1_645 (ec85815_4452_1_1249 P m t D (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_4452_1_607 (nat_lit 100) (ec85815_4452_1_1835 P m t D ec85815_4452_1_323 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_4452_1_1127 P m t D) (ec85815_4452_1_1397 P m t D))) (ec85815_4452_1_1843 P m t D ec85815_4452_1_379 (ec85815_4452_1_539 P) (ec85815_4452_1_1176 P m t D) (ec85815_4452_1_1369 P m t D)) (ec85815_4452_1_865 P)))) (ec85815_4452_1_1693 P m t D)))))

omit hf hc in
theorem ec85815_5235_1_8 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hf hc in
theorem ec85815_5235_1_9 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5235_1_8 P).2

omit hf hc in
theorem ec85815_5235_1_13 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → And (@LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)) (And (@LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 400) (@instOfNatAtLeastTwo.{0} Real (nat_lit 400) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 399) (instOfNatNat (nat_lit 399))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398)))))))) (Real.log (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i)))) (@LE.le.{0} Real Real.instLE (Real.log (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P i))) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 399) (@instOfNatAtLeastTwo.{0} Real (nat_lit 399) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 398) (instOfNatNat (nat_lit 398))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 397) (instOfNatNat (nat_lit 397)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.prime_bounds P i hi

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_18

omit hf hc in
theorem ec85815_5235_1_71 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_5235_1_69 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_5235_1_69 P))) (ec85815_5235_1_69 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_5235_1_69 P)

omit hf hc in
theorem ec85815_5235_1_74 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_5235_1_69 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5235_1_71 P).1

omit hf hc in
theorem ec85815_5235_1_79 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec85815_5235_1_78 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_5235_1_78 P))) (ec85815_5235_1_78 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec85815_5235_1_78 P)

omit hf hc in
theorem ec85815_5235_1_84 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5235_1_80 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5235_1_80 P) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5235_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec85815_5235_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5235_1_80 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5235_1_80 P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5235_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5235_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5235_1_80 P) → @LE.le.{0} Real Real.instLE (ec85815_5235_1_80 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_80 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5235_1_80 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)

omit hf hc in
theorem ec85815_5235_1_95 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89 ec85815_5235_1_18 ec85815_5235_1_89 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_5235_1_18 ec85815_5235_1_89

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_101 :
    Nat :=
  ec85815_5235_1_97 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_102 :
    Nat :=
  ec85815_5235_1_98 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_103 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_104 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_5235_1_102

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_105 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_4

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_106 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5235_1_101

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_107 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_5235_1_101

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_108 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_19

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_109 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_19

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_110 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 169372678754173951)) ec85815_5235_1_106

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_111 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_112 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_32

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_113 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_5235_1_111

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_115 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5235_1_112

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_116 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_40

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_117 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_40

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_118 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_119 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_120 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_47

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_121 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_47

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_122 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_48

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_123 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_48

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_124 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_5235_1_120

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_125 :
    Nat :=
  Nat.mul (nat_lit 10000) ec85815_5235_1_121

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_126 :
    Nat :=
  Nat.mul (nat_lit 400) ec85815_5235_1_120

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_127 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_49

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_128 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_49

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_129 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_54

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_130 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_54

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_131 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_132 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_57

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_133 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5235_1_132

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_134 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_135 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_61

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_136 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_63

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_137 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_63

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_138 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5235_1_137

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_139 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_66

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_140 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_66

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_141 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_5235_1_139

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_142 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_70

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_143 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_70

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_144 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_75

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_145 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_75

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_146 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5235_1_144

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_147 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_148 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_81

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_149 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5235_1_145

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_150 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_151 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_83

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_152 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_153 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_85

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_154 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5235_1_150

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_155 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_86

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_156 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_86

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_158 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_87

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_159 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_87

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_160 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_91

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_161 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_91

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_162 :
    Nat :=
  ec85815_5235_1_98 ec85815_5235_1_93

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_163 :
    Nat :=
  ec85815_5235_1_97 ec85815_5235_1_93

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_165 :
    Nat :=
  Nat.add ec85815_5235_1_103 ec85815_5235_1_108

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_166 :
    Nat :=
  ec85815_5235_1_6 ec85815_5235_1_165

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_167 :
    Nat :=
  Nat.add ec85815_5235_1_104 ec85815_5235_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_168 :
    Nat :=
  Nat.add ec85815_5235_1_119 ec85815_5235_1_107

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_169 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2464237474329599)) ec85815_5235_1_167

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_170 :
    Nat :=
  Nat.add ec85815_5235_1_122 ec85815_5235_1_105

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_171 :
    Nat :=
  Nat.add ec85815_5235_1_127 ec85815_5235_1_107

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_172 :
    Nat :=
  ec85815_5235_1_6 ec85815_5235_1_170

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_173 :
    Nat :=
  Nat.add ec85815_5235_1_118 ec85815_5235_1_120

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_174 :
    Nat :=
  ec85815_5235_1_7 ec85815_5235_1_173

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_175 :
    Nat :=
  Nat.add ec85815_5235_1_130 ec85815_5235_1_116

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_176 :
    Nat :=
  Nat.add ec85815_5235_1_111 ec85815_5235_1_131

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_177 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74217034520985599)) ec85815_5235_1_176

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_178 :
    Nat :=
  Nat.add ec85815_5235_1_109 ec85815_5235_1_140

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_179 :
    Nat :=
  ec85815_5235_1_6 ec85815_5235_1_178

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_180 :
    Nat :=
  Nat.add ec85815_5235_1_128 ec85815_5235_1_129

omit hf hc in
theorem ec85815_5235_1_182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5235_1_80 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5235_1_84 P).1 (ec85815_5235_1_79 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5235_1_72 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec85815_5235_1_74 P) (ec85815_5235_1_9 P))

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_184 :
    Nat :=
  Nat.add ec85815_5235_1_113 ec85815_5235_1_146

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_185 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 289910291097599)) ec85815_5235_1_184

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_186 :
    Nat :=
  Nat.add ec85815_5235_1_133 ec85815_5235_1_134

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_187 :
    Nat :=
  Nat.add ec85815_5235_1_125 ec85815_5235_1_148

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_188 :
    Nat :=
  Nat.add ec85815_5235_1_117 ec85815_5235_1_158

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_189 :
    Nat :=
  ec85815_5235_1_2 ec85815_5235_1_187

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_190 :
    Nat :=
  Nat.add ec85815_5235_1_141 ec85815_5235_1_136

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_191 :
    Nat :=
  Nat.add ec85815_5235_1_149 ec85815_5235_1_135

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_192 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41231685844991)) ec85815_5235_1_190

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_194 :
    Nat :=
  Nat.add ec85815_5235_1_160 ec85815_5235_1_124

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_195 :
    Nat :=
  ec85815_5235_1_6 ec85815_5235_1_191

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_196 :
    Nat :=
  Nat.add ec85815_5235_1_126 ec85815_5235_1_163

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_197 :
    Nat :=
  Nat.add ec85815_5235_1_147 ec85815_5235_1_142

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_198 :
    Nat :=
  ec85815_5235_1_2 ec85815_5235_1_196

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_199 :
    Nat :=
  ec85815_5235_1_2 ec85815_5235_1_197

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_200 :
    Nat :=
  Nat.add ec85815_5235_1_143 ec85815_5235_1_156

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_201 :
    Nat :=
  Nat.add ec85815_5235_1_110 ec85815_5235_1_169

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_202 :
    Nat :=
  ec85815_5235_1_2 ec85815_5235_1_200

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_203 :
    Nat :=
  Nat.add ec85815_5235_1_152 ec85815_5235_1_155

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_205 :
    Nat :=
  Nat.add ec85815_5235_1_162 ec85815_5235_1_153

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_206 :
    Nat :=
  Nat.add ec85815_5235_1_159 ec85815_5235_1_161

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_207 :
    Nat :=
  ec85815_5235_1_2 ec85815_5235_1_205

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_208 :
    Nat :=
  Nat.add ec85815_5235_1_138 ec85815_5235_1_168

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_209 :
    Nat :=
  ec85815_5235_1_7 ec85815_5235_1_208

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_210 :
    Nat :=
  Nat.add ec85815_5235_1_154 ec85815_5235_1_171

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_211 :
    Nat :=
  Nat.add ec85815_5235_1_186 ec85815_5235_1_123

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_212 :
    Nat :=
  ec85815_5235_1_6 ec85815_5235_1_211

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_214 :
    Nat :=
  Nat.add ec85815_5235_1_185 ec85815_5235_1_166

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_215 :
    Nat :=
  Nat.add ec85815_5235_1_203 ec85815_5235_1_151

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_216 :
    Nat :=
  ec85815_5235_1_2 ec85815_5235_1_215

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_218 :
    Nat :=
  Nat.add ec85815_5235_1_180 ec85815_5235_1_192

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_220 :
    Nat :=
  Nat.add ec85815_5235_1_188 ec85815_5235_1_201

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_221 :
    Nat :=
  Nat.add ec85815_5235_1_194 ec85815_5235_1_198

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_223 :
    Nat :=
  Nat.add ec85815_5235_1_209 ec85815_5235_1_179

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_224 :
    Nat :=
  Nat.add ec85815_5235_1_206 ec85815_5235_1_189

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_225 :
    Nat :=
  Nat.add ec85815_5235_1_212 ec85815_5235_1_177

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_228 :
    Nat :=
  Nat.add ec85815_5235_1_195 ec85815_5235_1_214

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_229 :
    Nat :=
  Nat.add ec85815_5235_1_174 ec85815_5235_1_218

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_230 :
    Nat :=
  Nat.add ec85815_5235_1_172 ec85815_5235_1_225

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_231 :
    Nat :=
  Nat.add ec85815_5235_1_216 ec85815_5235_1_210

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_233 :
    Nat :=
  Nat.add ec85815_5235_1_202 ec85815_5235_1_223

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_234 :
    Nat :=
  Nat.add ec85815_5235_1_199 ec85815_5235_1_224

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_235 :
    Nat :=
  Nat.add ec85815_5235_1_207 ec85815_5235_1_221

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_238 :
    Nat :=
  Nat.add ec85815_5235_1_175 ec85815_5235_1_231

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_241 :
    Nat :=
  Nat.add ec85815_5235_1_220 ec85815_5235_1_229

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_244 :
    Nat :=
  Nat.add ec85815_5235_1_230 ec85815_5235_1_228

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_247 :
    Nat :=
  Nat.add ec85815_5235_1_234 ec85815_5235_1_235

omit hf hc in
theorem ec85815_5235_1_248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)

omit hf hc in
theorem ec85815_5235_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)

omit hf hc in
theorem ec85815_5235_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)

omit hf hc in
theorem ec85815_5235_1_251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2507115855767621640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2507115855767621640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2507115855767621640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)

omit hf hc in
theorem ec85815_5235_1_253 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5235_1_252 P m i)

omit hf hc in
theorem ec85815_5235_1_256 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5235_1_252 P m i)

omit hf hc in
theorem ec85815_5235_1_257 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5235_1_252 P m i)

omit hf hc in
theorem ec85815_5235_1_259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5235_1_252 P m i)

omit hf hc in
theorem ec85815_5235_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5235_1_252 P m i)

omit hf hc in
theorem ec85815_5235_1_261 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5235_1_252 P m i)

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_263 :
    Nat :=
  Nat.add ec85815_5235_1_233 ec85815_5235_1_238

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_266 :
    Nat :=
  Nat.add ec85815_5235_1_241 ec85815_5235_1_247

omit hf hc in
@[reducible] noncomputable def ec85815_5235_1_267 :
    Nat :=
  Nat.add ec85815_5235_1_244 ec85815_5235_1_263

omit hf hc in
theorem ec85815_5235_1_268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_93 (ec85815_5235_1_245 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_93 (ec85815_5235_1_78 P) (ec85815_5235_1_245 P m i) (ec85815_5235_1_248 P m i)

omit hf hc in
theorem ec85815_5235_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_91 (ec85815_5235_1_243 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_91 (ec85815_5235_1_68 P) (ec85815_5235_1_243 P m i) (ec85815_5235_1_268 P m i)

omit hf hc in
theorem ec85815_5235_1_270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_87 (ec85815_5235_1_242 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_87 (ec85815_5235_1_76 P) (ec85815_5235_1_242 P m i) (ec85815_5235_1_269 P m i)

omit hf hc in
theorem ec85815_5235_1_271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_86 (ec85815_5235_1_240 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_86 (ec85815_5235_1_10 P) (ec85815_5235_1_240 P m i) (ec85815_5235_1_270 P m i)

omit hf hc in
theorem ec85815_5235_1_272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_85 (ec85815_5235_1_239 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_85 (ec85815_5235_1_82 P) (ec85815_5235_1_239 P m i) (ec85815_5235_1_271 P m i)

omit hf hc in
theorem ec85815_5235_1_277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_83 (ec85815_5235_1_237 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_83 (ec85815_5235_1_90 P) (ec85815_5235_1_237 P m i) (ec85815_5235_1_272 P m i)

omit hf hc in
theorem ec85815_5235_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_90 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_83) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_83 (ec85815_5235_1_90 P) (ec85815_5235_1_237 P m i) (ec85815_5235_1_272 P m i)

omit hf hc in
theorem ec85815_5235_1_283 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_81 (ec85815_5235_1_236 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_81 (ec85815_5235_1_69 P) (ec85815_5235_1_236 P m i) (ec85815_5235_1_277 P m i)

omit hf hc in
theorem ec85815_5235_1_291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_75 (ec85815_5235_1_232 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_75 ec85815_5235_1_11 (ec85815_5235_1_232 P m i) (ec85815_5235_1_283 P m i)

omit hf hc in
theorem ec85815_5235_1_297 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_70 (ec85815_5235_1_227 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_70 (ec85815_5235_1_77 P) (ec85815_5235_1_227 P m i) (ec85815_5235_1_291 P m i)

omit hf hc in
theorem ec85815_5235_1_304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_66 (ec85815_5235_1_226 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_66 (ec85815_5235_1_24 P) (ec85815_5235_1_226 P m i) (ec85815_5235_1_297 P m i)

omit hf hc in
theorem ec85815_5235_1_306 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_63 (ec85815_5235_1_222 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_63 (ec85815_5235_1_59 P) (ec85815_5235_1_222 P m i) (ec85815_5235_1_304 P m i)

omit hf hc in
theorem ec85815_5235_1_312 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_61 (ec85815_5235_1_219 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_61 ec85815_5235_1_15 (ec85815_5235_1_219 P m i) (ec85815_5235_1_306 P m i)

omit hf hc in
theorem ec85815_5235_1_317 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_57 (ec85815_5235_1_217 P m i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_57 ec85815_5235_1_14 (ec85815_5235_1_217 P m i) (ec85815_5235_1_312 P m i)

omit hf hc in
theorem ec85815_5235_1_322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_54 (ec85815_5235_1_213 P m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_54 (ec85815_5235_1_38 P i) (ec85815_5235_1_213 P m) (ec85815_5235_1_317 P m i)

omit hf hc in
theorem ec85815_5235_1_323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_38 P i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_54) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_54 (ec85815_5235_1_38 P i) (ec85815_5235_1_213 P m) (ec85815_5235_1_317 P m i)

omit hf hc in
theorem ec85815_5235_1_325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_25 m) ec85815_5235_1_116 → @LT.lt.{0} Real Real.instLT (ec85815_5235_1_38 P i) (ec85815_5235_1_25 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_130 ec85815_5235_1_116) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_261 P m i (ec85815_5235_1_38 P i) (ec85815_5235_1_25 m) ec85815_5235_1_130 ec85815_5235_1_116 (ec85815_5235_1_323 P m i)

omit hf hc in
theorem ec85815_5235_1_327 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_49 (ec85815_5235_1_204 P m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_49 (ec85815_5235_1_88 P) (ec85815_5235_1_204 P m) (ec85815_5235_1_322 P m i)

omit hf hc in
theorem ec85815_5235_1_332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_48 (ec85815_5235_1_193 P m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_48 ec85815_5235_1_17 (ec85815_5235_1_193 P m) (ec85815_5235_1_327 P m i)

omit hf hc in
theorem ec85815_5235_1_337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_47 (ec85815_5235_1_183 P m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_47 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5235_1_183 P m) (ec85815_5235_1_332 P m i)

omit hf hc in
theorem ec85815_5235_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_45 (ec85815_5235_1_164 P m) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_45 (ec85815_5235_1_55 P) (ec85815_5235_1_164 P m) (ec85815_5235_1_337 P m i)

omit hf hc in
theorem ec85815_5235_1_349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_40 (ec85815_5235_1_157 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_40 (ec85815_5235_1_25 m) (ec85815_5235_1_157 P) (ec85815_5235_1_346 P m i)

omit hf hc in
theorem ec85815_5235_1_350 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (ec85815_5235_1_25 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_40 (ec85815_5235_1_25 m) (ec85815_5235_1_157 P) (ec85815_5235_1_346 P m i)

omit hf hc in
theorem ec85815_5235_1_351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5235_1_25 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 ec85815_5235_1_40) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i ec85815_5235_1_40 (ec85815_5235_1_25 m) (ec85815_5235_1_157 P) (ec85815_5235_1_346 P m i)

omit hf hc in
theorem ec85815_5235_1_356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) ec85815_5235_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 ec85815_5235_1_32) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i ec85815_5235_1_32 ec85815_5235_1_56 (ec85815_5235_1_114 P) (ec85815_5235_1_349 P m i)

omit hf hc in
theorem ec85815_5235_1_357 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_32 (ec85815_5235_1_114 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_32 ec85815_5235_1_56 (ec85815_5235_1_114 P) (ec85815_5235_1_349 P m i)

omit hf hc in
theorem ec85815_5235_1_359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_76 P) ec85815_5235_1_158 → @LE.le.{0} Real Real.instLE (ec85815_5235_1_25 m) (ec85815_5235_1_76 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_117 ec85815_5235_1_158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_260 P m i (ec85815_5235_1_25 m) (ec85815_5235_1_76 P) ec85815_5235_1_117 ec85815_5235_1_158 (ec85815_5235_1_351 P m i)

omit hf hc in
theorem ec85815_5235_1_362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_19 ec85815_5235_1_92 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_19 (ec85815_5235_1_34 P) ec85815_5235_1_92 (ec85815_5235_1_357 P m i)

omit hf hc in
theorem ec85815_5235_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5235_1_56) (Nat.mul (nat_lit 100) ec85815_5235_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_256 P m i ec85815_5235_1_56 ec85815_5235_1_112 (nat_lit 100) (ec85815_5235_1_356 P m i)

omit hf hc in
theorem ec85815_5235_1_369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) ec85815_5235_1_4 ec85815_5235_1_44 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_249 P m i ec85815_5235_1_4 ec85815_5235_1_65 ec85815_5235_1_44 (ec85815_5235_1_362 P m i)

omit hf hc in
theorem ec85815_5235_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5235_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5235_1_94 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_250 P m i (nat_lit 1) ec85815_5235_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2507115855767621640)) (ec85815_5235_1_369 P m i)

omit hf hc in
theorem ec85815_5235_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i)) ec85815_5235_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5235_1_94 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_251 P m i (nat_lit 1) ec85815_5235_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2507115855767621640)) (ec85815_5235_1_369 P m i)

omit hf hc in
theorem ec85815_5235_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5235_1_30)) (Nat.mul (nat_lit 69) ec85815_5235_1_102) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_259 P m i ec85815_5235_1_30 ec85815_5235_1_102 (nat_lit 69) (ec85815_5235_1_377 P m i)

omit hf hc in
theorem ec85815_5235_1_389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5235_1_30 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add (nat_lit 0) ec85815_5235_1_101) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_261 P m i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5235_1_30 (nat_lit 0) ec85815_5235_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5235_1_252 P m i)) (ec85815_5235_1_378 P m i)

omit hf hc in
theorem ec85815_5235_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add (nat_lit 0) ec85815_5235_1_101) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_389 P m i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_5235_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5235_1_56) ec85815_5235_1_115 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5235_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5235_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_104 ec85815_5235_1_115) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_261 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5235_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5235_1_56) ec85815_5235_1_104 ec85815_5235_1_115 (ec85815_5235_1_385 P m i)

omit hf hc in
theorem ec85815_5235_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 169372678754173951)) ec85815_5235_1_106) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_106 Bool.true (nat_lit 169372678754173951) (ec85815_5235_1_390 P m i)

omit hf hc in
theorem ec85815_5235_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (ec85815_5235_1_25 m) (ec85815_5235_1_76 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_117 ec85815_5235_1_158) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_359 P m i (ec85815_5235_1_251 P m i ec85815_5235_1_87 (ec85815_5235_1_76 P) (ec85815_5235_1_242 P m i) (ec85815_5235_1_269 P m i))

omit hf hc in
theorem ec85815_5235_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_169 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_110 ec85815_5235_1_169) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_110 ec85815_5235_1_169 Bool.true Bool.true (ec85815_5235_1_393 P m i)

omit hf hc in
theorem ec85815_5235_1_420 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (ec85815_5235_1_38 P i) (ec85815_5235_1_25 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_130 ec85815_5235_1_116) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_325 P m i (ec85815_5235_1_350 P m i)

omit hf hc in
theorem ec85815_5235_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5235_1_30) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5235_1_56) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_104 ec85815_5235_1_115) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_391 P m i (ec85815_5235_1_366 P m i)

omit hf hc in
theorem ec85815_5235_1_436 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_104 ec85815_5235_1_115) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_435 P m i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_5235_1_438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 2464237474329599)) ec85815_5235_1_167) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_167 Bool.true (nat_lit 2464237474329599) (ec85815_5235_1_436 P m i)

omit hf hc in
theorem ec85815_5235_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_110 ec85815_5235_1_169) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_395 P m i (ec85815_5235_1_438 P m i)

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
theorem ec27420_3653_1_269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec27420_3653_1_230 P) (ec27420_3653_1_102 P) ec27420_3653_1_149 → @LT.lt.{0} Real Real.instLT (ec27420_3653_1_106 P) (ec27420_3653_1_102 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_140 ec27420_3653_1_149) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_243 P (ec27420_3653_1_106 P) (ec27420_3653_1_102 P) ec27420_3653_1_140 ec27420_3653_1_149 (ec27420_3653_1_265 P)

omit hy in
theorem ec27420_3653_1_288 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec27420_3653_1_27 P) (ec27420_3653_1_14 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_162 ec27420_3653_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_236 P (ec27420_3653_1_27 P) (ec27420_3653_1_14 P) ec27420_3653_1_162 ec27420_3653_1_139 (ec27420_3653_1_234 P ec27420_3653_1_91 (ec27420_3653_1_27 P) (ec27420_3653_1_227 P) (ec27420_3653_1_233 P)) (ec27420_3653_1_267 P)

omit hy in
theorem ec27420_3653_1_301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_162 ec27420_3653_1_139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_288 P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec27420_3653_1_17 P) (ec27420_3653_1_0 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec27420_3653_1_69 (ec27420_3653_1_17 P) ec27420_3653_1_246 (ec27420_3653_1_73 P)))

omit hy in
theorem ec27420_3653_1_308 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.mul (Nat.succ (nat_lit 98303999)) ec27420_3653_1_192) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_235 P ec27420_3653_1_192 Bool.false (nat_lit 98303999) (ec27420_3653_1_301 P)

omit hy in
theorem ec27420_3653_1_330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec27420_3653_1_106 P) (ec27420_3653_1_102 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_140 ec27420_3653_1_149) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_269 P (ec27420_3653_1_231 P ec27420_3653_1_72 (ec27420_3653_1_102 P) (ec27420_3653_1_217 P) (ec27420_3653_1_252 P))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


