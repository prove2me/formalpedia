-- Prove2me | Definitions.hex_46.hex_78.Def_OAIQ844VE504
-- name    : OAIQ844VE504
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:19:56.442505+00:00
-- url     : https://prove2.me/theorems/4678c29d-e0dd-5054-b392-c508f5afdbb0
-- title:
--   Definitions bundle OAIQ844VE504 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 131 declarations of OpenAI's Lean: 49 definitions and 82 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_223`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_249`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_287`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_314`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_315`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_326`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_330`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_343`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_349`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_355`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_365`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_366`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_373`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_376`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_383`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_385`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_402`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_406`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_414`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_424`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_435`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_436`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_454`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_572`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_574`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_578`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_579` and 9 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE496`, `OAIQ844VE497`, `OAIQ844VE498`, `OAIQ844VE499` and `OAIQ844VE500` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE509`, `OAIQ844VE510`, `OAIQ844VE511`, `OAIQ844VE512`, `OAIQ844VE513` and `OAIQ844VE514`.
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
import Definitions.hex_c5.hex_4c.Def_OAIQ844VE497
import Definitions.hex_c0.hex_82.Def_OAIQ844VE498
import Definitions.hex_92.hex_c6.Def_OAIQ844VE499
import Definitions.hex_91.hex_41.Def_OAIQ844VE500

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatMstar _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
theorem ec85815_4452_1_1482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec85815_4452_1_51) (Nat.mul (nat_lit 1) ec85815_4452_1_1046) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1389 P C f m ν t D (nat_lit 1) (ec85815_4452_1_1448 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_61 ec85815_4452_1_1065 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_96 ec85815_4452_1_61) (Nat.add ec85815_4452_1_1054 ec85815_4452_1_1065) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1385 P C f m ν t D ec85815_4452_1_96 ec85815_4452_1_61 ec85815_4452_1_1054 ec85815_4452_1_1065 (ec85815_4452_1_1482 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_96 ec85815_4452_1_61) (Nat.add ec85815_4452_1_1054 ec85815_4452_1_1065) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1507 P C f m ν t D (ec85815_4452_1_1416 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1577 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT ec85815_4452_1_474 ec85815_4452_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1317 P m t D) (Nat.add ec85815_4452_1_650 ec85815_4452_1_615) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1467 P m t D (ec85815_4452_1_1479 P m t D)

omit hf hc in
theorem ec85815_4452_1_1619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real ec85815_4452_1_54 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_96 ec85815_4452_1_61) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1044 ec85815_4452_1_1190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1521 P C f m ν t D (ec85815_4452_1_1542 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1044 ec85815_4452_1_1190) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1619 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4452_1_1628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1259) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1259 Bool.false (nat_lit 12799) (ec85815_4452_1_1620 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_60 ec85815_4452_1_896 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_482 f) ec85815_4452_1_60) (Nat.add ec85815_4452_1_991 ec85815_4452_1_896) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1385 P C f m ν t D (ec85815_4452_1_482 f) ec85815_4452_1_60 ec85815_4452_1_991 ec85815_4452_1_896 (ec85815_4452_1_1631 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_442 f))) ec85815_4452_1_914 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_442 f) ec85815_4452_1_914 (ec85815_4452_1_1684 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_476 f) ec85815_4452_1_1031 → @Eq.{1} Real (ec85815_4452_1_476 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_442 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_914 ec85815_4452_1_1031) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1378 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_442 f)) (ec85815_4452_1_476 f) ec85815_4452_1_914 ec85815_4452_1_1031 (ec85815_4452_1_1687 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) ec85815_4452_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_267 ec85815_4452_1_60 (ec85815_4452_1_1096 f D) (ec85815_4452_1_1690 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1707 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_781 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_84 (ec85815_4452_1_781 f) ec85815_4452_1_651 (ec85815_4452_1_1703 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_84 ec85815_4452_1_651 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_84 (ec85815_4452_1_781 f) ec85815_4452_1_651 (ec85815_4452_1_1703 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_24 ec85815_4452_1_455 ec85815_4452_1_305 (ec85815_4452_1_1708 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) ec85815_4452_1_455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_24) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_24 ec85815_4452_1_455 ec85815_4452_1_305 (ec85815_4452_1_1708 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1715 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_24 ec85815_4452_1_305 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_24 ec85815_4452_1_455 ec85815_4452_1_305 (ec85815_4452_1_1708 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1716 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_482 f) ec85815_4452_1_60) ec85815_4452_1_1121 → @Eq.{1} Real (ec85815_4452_1_781 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_482 f) ec85815_4452_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_872 ec85815_4452_1_1121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D (ec85815_4452_1_781 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_482 f) ec85815_4452_1_60) ec85815_4452_1_872 ec85815_4452_1_1121 (ec85815_4452_1_1709 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) ec85815_4452_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D (nat_lit 1) ec85815_4452_1_111 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2213444)) (ec85815_4452_1_1715 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_4452_1_455) (Nat.mul (nat_lit 100) ec85815_4452_1_847) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1381 P C f m ν t D ec85815_4452_1_455 ec85815_4452_1_847 (nat_lit 100) (ec85815_4452_1_1714 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec85815_4452_1_455)) (Nat.mul (nat_lit 594) ec85815_4452_1_857) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1383 P C f m ν t D ec85815_4452_1_455 ec85815_4452_1_857 (nat_lit 594) (ec85815_4452_1_1713 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1723 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_103 ec85815_4452_1_1079 → @LE.le.{0} Real Real.instLE ec85815_4452_1_478 ec85815_4452_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_868 ec85815_4452_1_1079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1384 P C f m ν t D ec85815_4452_1_478 ec85815_4452_1_103 ec85815_4452_1_868 ec85815_4452_1_1079 (ec85815_4452_1_1720 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add (nat_lit 0) ec85815_4452_1_823) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1377 P C f m ν t D OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_4452_1_111 (nat_lit 0) ec85815_4452_1_823 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_4452_1_1375 P C f m ν t D)) (ec85815_4452_1_1718 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add (nat_lit 0) ec85815_4452_1_823) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1725 P C f m ν t D OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_4452_1_1728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 11660)) ec85815_4452_1_850) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_850 Bool.true (nat_lit 11660) (ec85815_4452_1_1726 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1729 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1088 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_877 ec85815_4452_1_1088) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_877 ec85815_4452_1_1088 Bool.true Bool.true (ec85815_4452_1_1728 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE ec85815_4452_1_478 ec85815_4452_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_868 ec85815_4452_1_1079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1723 P C f m ν t D (ec85815_4452_1_1381 P C f m ν t D ec85815_4452_1_61 ec85815_4452_1_1065 (nat_lit 256) (ec85815_4452_1_1416 P C f m ν t D))

omit hf hc in
theorem ec85815_4452_1_1733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_868 ec85815_4452_1_1079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1732 P C f m ν t D ec85815_4452_1_338

omit hf hc in
theorem ec85815_4452_1_1735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 49)) ec85815_4452_1_1152) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1152 Bool.false (nat_lit 49) (ec85815_4452_1_1733 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real ec85815_4452_1_51 ec85815_4452_1_455 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1049 ec85815_4452_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1484 P C f m ν t D (ec85815_4452_1_1714 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1739 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1049 ec85815_4452_1_847) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1738 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit hf hc in
theorem ec85815_4452_1_1743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1140) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1140 Bool.false (nat_lit 12799) (ec85815_4452_1_1739 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1748 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1148 ec85815_4452_1_1300) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1148 ec85815_4452_1_1300 Bool.false Bool.false (ec85815_4452_1_1743 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (ec85815_4452_1_97 m) (ec85815_4452_1_781 f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1039 ec85815_4452_1_869) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1538 P C f m ν t D (ec85815_4452_1_1707 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_476 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_442 f)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_914 ec85815_4452_1_1031) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1694 P C f m ν t D (ec85815_4452_1_1563 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_914 ec85815_4452_1_1031) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1750 P C f m ν t D (ec85815_4452_1_438 f).1

omit hf hc in
theorem ec85815_4452_1_1754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1146) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1146 Bool.false (nat_lit 12799) (ec85815_4452_1_1751 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1039 ec85815_4452_1_869) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1749 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_4452_1_57 m) (ec85815_4452_1_762 f) hc.2.1 (ec85815_4452_1_1396 P C f m ν hf hc))

omit hf hc in
theorem ec85815_4452_1_1759 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1137) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1137 Bool.false (nat_lit 12799) (ec85815_4452_1_1755 P C f m ν hf hc t D)

omit hf hc in
theorem ec85815_4452_1_1760 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1149 ec85815_4452_1_1340) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1149 ec85815_4452_1_1340 Bool.false Bool.false (ec85815_4452_1_1754 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1762 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1258 ec85815_4452_1_1262) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1666 P C f m ν t D (ec85815_4452_1_1628 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1168 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1141 ec85815_4452_1_1168) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1141 ec85815_4452_1_1168 Bool.false Bool.true (ec85815_4452_1_1759 P C f m ν hf hc t D)

omit hf hc in
theorem ec85815_4452_1_1774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1193 ec85815_4452_1_1154) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1552 P C f m ν t D (ec85815_4452_1_1735 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1777 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_482 f) ec85815_4452_1_60) (Nat.add ec85815_4452_1_991 ec85815_4452_1_896) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1633 P C f m ν t D (ec85815_4452_1_1696 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1797 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_781 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_482 f) ec85815_4452_1_60) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_872 ec85815_4452_1_1121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1716 P C f m ν t D (ec85815_4452_1_1777 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_872 ec85815_4452_1_1121) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1797 P C f m ν t D ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_4452_1_762 f) (ec85815_4452_1_454 f) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_4452_1_432 (ec85815_4452_1_454 f) Bool.false (nat_lit 20) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 20))) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_4452_1_1159 P f hf))

omit hf hc in
theorem ec85815_4452_1_1799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1185) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1185 Bool.false (nat_lit 12799) (ec85815_4452_1_1798 P C f m ν hf t D)

omit hf hc in
theorem ec85815_4452_1_1800 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1188 ec85815_4452_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1188 ec85815_4452_1_1313 Bool.false Bool.false (ec85815_4452_1_1799 P C f m ν hf t D)

omit hf hc in
theorem ec85815_4452_1_1805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1149 ec85815_4452_1_1340) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1760 P C f m ν t D (ec85815_4452_1_1762 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1345 ec85815_4452_1_1334) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1345 ec85815_4452_1_1334 Bool.false Bool.false (ec85815_4452_1_1805 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1148 ec85815_4452_1_1300) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1748 P C f m ν t D (ec85815_4452_1_1774 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1345 ec85815_4452_1_1334) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1806 P C f m ν t D (ec85815_4452_1_1807 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1188 ec85815_4452_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1800 P C f m ν hf t D (ec85815_4452_1_1809 P C f m ν hf t D h)

omit hf hc in
theorem ec85815_4452_1_1820 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1343 ec85815_4452_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1816 P C f m ν hf t D h (ec85815_4452_1_1817 P C f m ν hf t D h)

omit hf hc in
theorem ec85815_4452_1_1821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1386 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1370 ec85815_4452_1_1386) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1370 ec85815_4452_1_1386 Bool.false Bool.true (ec85815_4452_1_1820 P C f m ν hf t D h)

omit hf hc in
theorem ec85815_5068_1_372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_366 P f) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_366 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5068_1_366 P f)

omit hf hc in
theorem ec85815_5068_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), Not (@LE.le.{0} Real Real.instLE (ec85815_5068_1_238 P f) (ec85815_5068_1_130 f)) → @LT.lt.{0} Real Real.instLT (ec85815_5068_1_130 f) (ec85815_5068_1_238 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_5068_1_238 P f) (ec85815_5068_1_130 f))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_5068_1_238 P f) (ec85815_5068_1_130 f) h

omit hf hc in
theorem ec85815_5526_1_12 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (@LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.2

omit hf hc in
theorem ec85815_5526_1_34 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).2.1

omit hf hc in
theorem ec85815_5526_1_40 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
theorem ec85815_5526_1_59 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 10000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9999) (instOfNatNat (nat_lit 9999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 9998) (instOfNatNat (nat_lit 9998))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_12 P).2

omit hf hc in
theorem ec85815_5526_1_60 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) (@OfNat.ofNat.{0} Nat (nat_lit 300) (instOfNatNat (nat_lit 300)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_12 P).1

omit hf hc in
theorem ec85815_5526_1_62 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.span P (@OfNat.ofNat.{0} Real (nat_lit 220) (@instOfNatAtLeastTwo.{0} Real (nat_lit 220) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 219) (instOfNatNat (nat_lit 219))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 218) (instOfNatNat (nat_lit 218)))))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.rate_lo P C i

omit hf hc in
theorem ec85815_5526_1_73 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Neg.neg.{0} Real Real.instNeg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_121

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_182 :
    Nat :=
  ec85815_5526_1_137 (nat_lit 1)

omit hf hc in
theorem ec85815_5526_1_201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → And (@LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (And (@LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) (@LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast m) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 3) (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.size P C f m ν hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_211 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_219 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_223 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_229 :
    Nat :=
  ec85815_5526_1_202 (nat_lit 1)

omit hf hc in
theorem ec85815_5526_1_232 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_5526_1_160) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16124) ec85815_5526_1_160

omit hf hc in
theorem ec85815_5526_1_233 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec85815_5526_1_154) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1056212) ec85815_5526_1_154

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_239 :
    Nat :=
  ec85815_5526_1_223 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_240 :
    Nat :=
  ec85815_5526_1_137 ec85815_5526_1_7

omit hf hc in
theorem ec85815_5526_1_247 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_5526_1_160) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16124) ec85815_5526_1_160 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16124) ec85815_5526_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_249 :
    Nat :=
  ec85815_5526_1_211 (nat_lit 1)

omit hf hc in
theorem ec85815_5526_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_5526_1_160), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 s ec85815_5526_1_160 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16124) ec85815_5526_1_160

omit hf hc in
theorem ec85815_5526_1_269 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec85815_5526_1_154) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1056212) ec85815_5526_1_154 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154 slots) k Bool.true → @LT.lt.{0} Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1056212) ec85815_5526_1_154

omit hf hc in
theorem ec85815_5526_1_277 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_5526_1_160) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_160 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16124) ec85815_5526_1_160

omit hf hc in
theorem ec85815_5526_1_279 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec85815_5526_1_154) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_154 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1056212) ec85815_5526_1_154

omit hf hc in
theorem ec85815_5526_1_282 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec85815_5526_1_154), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 s ec85815_5526_1_154 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1056212) ec85815_5526_1_154

omit hf hc in
theorem ec85815_5526_1_284 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) ec85815_5526_1_154) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1056212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1056212) ec85815_5526_1_154 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1056212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1056212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1056212) ec85815_5526_1_154 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_154 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1056212) ec85815_5526_1_154

omit hf hc in
theorem ec85815_5526_1_285 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec85815_5526_1_160) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16124) ec85815_5526_1_160 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec85815_5526_1_160 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_160 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16124) ec85815_5526_1_160

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_287 :
    Nat :=
  ec85815_5526_1_219 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_314 :
    Nat :=
  Nat.mul (nat_lit 3519) ec85815_5526_1_239

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_315 :
    Nat :=
  Nat.mul (nat_lit 263925) ec85815_5526_1_249

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_326 :
    Nat :=
  ec85815_5526_1_211 ec85815_5526_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_330 :
    Nat :=
  Nat.mul (nat_lit 263925) ec85815_5526_1_229

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_343 :
    Nat :=
  ec85815_5526_1_202 ec85815_5526_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_349 :
    Nat :=
  Nat.mul (nat_lit 3519) ec85815_5526_1_287

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_355 :
    Nat :=
  ec85815_5526_1_223 ec85815_5526_1_48

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_365 :
    Nat :=
  ec85815_5526_1_219 ec85815_5526_1_48

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_366 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_240

omit hf hc in
theorem ec85815_5526_1_368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5526_1_38 P) ec85815_5526_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec85815_5526_1_38 P) ec85815_5526_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_373 :
    Nat → Nat :=
  Nat.add ec85815_5526_1_315

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_376 :
    Nat → Nat :=
  Nat.add ec85815_5526_1_314

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_383 :
    Nat :=
  ec85815_5526_1_219 ec85815_5526_1_93

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_385 :
    Nat :=
  ec85815_5526_1_211 ec85815_5526_1_104

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_402 :
    Nat :=
  ec85815_5526_1_223 ec85815_5526_1_93

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_406 :
    Nat :=
  Nat.mul (nat_lit 64) ec85815_5526_1_343

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_414 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_365

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_424 :
    Nat :=
  ec85815_5526_1_202 ec85815_5526_1_104

omit hf hc in
theorem ec85815_5526_1_429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_38 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5526_1_38 P) ec85815_5526_1_94)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5526_1_38 P) ec85815_5526_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_5526_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_38 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_38 P) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_38 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5526_1_38 P) ec85815_5526_1_94) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_5526_1_38 P) ec85815_5526_1_94 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
theorem ec85815_5526_1_431 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5526_1_38 P) ec85815_5526_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_5526_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_38 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_429 P).2.1

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_435 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_402

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_436 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_383

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_454 :
    Nat :=
  Nat.mul (nat_lit 64) ec85815_5526_1_424

omit hf hc in
theorem ec85815_5526_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_192 P C) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_169 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_192 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_169 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_192 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_169 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_192 P C) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_192 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_169 P i) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_169 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_192 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_169 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_192 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_169 P i))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)).2.2.2.2.2

omit hf hc in
theorem ec85815_5526_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_192 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_169 P i) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec85815_5526_1_192 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_169 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_192 P C) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_192 P C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5526_1_169 P i) → @LE.le.{0} Real Real.instLE (ec85815_5526_1_169 P i) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_192 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_169 P i)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_192 P C) (ec85815_5526_1_169 P i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_192 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_169 P i)))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ (ec85815_5526_1_504 P C i).2

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_572 :
    Nat :=
  Nat.add ec85815_5526_1_402 ec85815_5526_1_365

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_574 :
    Nat :=
  ec85815_5526_1_373 ec85815_5526_1_406

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_578 :
    Nat :=
  ec85815_5526_1_376 ec85815_5526_1_414

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_579 :
    Nat :=
  Nat.add ec85815_5526_1_355 ec85815_5526_1_383

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_582 :
    Nat :=
  Nat.add ec85815_5526_1_326 ec85815_5526_1_424

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_584 :
    Nat :=
  Nat.add ec85815_5526_1_385 ec85815_5526_1_343

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_592 :
    Nat :=
  ec85815_5526_1_373 ec85815_5526_1_454

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_593 :
    Nat :=
  ec85815_5526_1_376 ec85815_5526_1_436

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_602 :
    Nat :=
  ec85815_5526_1_51 ec85815_5526_1_582

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_607 :
    Nat :=
  ec85815_5526_1_25 ec85815_5526_1_572

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_609 :
    Nat :=
  ec85815_5526_1_25 ec85815_5526_1_579

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_610 :
    Nat :=
  ec85815_5526_1_51 ec85815_5526_1_584

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_915 :
    Nat :=
  Nat.add ec85815_5526_1_578 ec85815_5526_1_609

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
@[reducible] noncomputable def ec27420_3653_1_111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1346053119)) ec27420_3653_1_105

omit hy in
@[reducible] noncomputable def ec27420_3653_1_136 :
    Nat :=
  Nat.mul (nat_lit 380) ec27420_3653_1_130

omit hy in
theorem ec27420_3653_1_188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec27420_3653_1_82 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec27420_3653_1_89 P).1 (ec27420_3653_1_81 P).1 (ec27420_3653_1_148 P)

omit hy in
@[reducible] noncomputable def ec27420_3653_1_194 :
    Nat :=
  Nat.add ec27420_3653_1_153 ec27420_3653_1_157

omit hy in
@[reducible] noncomputable def ec27420_3653_1_208 :
    Nat :=
  Nat.add ec27420_3653_1_204 ec27420_3653_1_111

omit hy in
@[reducible] noncomputable def ec27420_3653_1_220 :
    Nat :=
  Nat.add ec27420_3653_1_208 ec27420_3653_1_205

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


