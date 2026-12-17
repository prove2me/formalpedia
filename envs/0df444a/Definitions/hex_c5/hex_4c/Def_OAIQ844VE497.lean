-- Prove2me | Definitions.hex_c5.hex_4c.Def_OAIQ844VE497
-- name    : OAIQ844VE497
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T03:07:13.300543+00:00
-- url     : https://prove2.me/theorems/c54c414e-a1e4-52a6-9f21-575b249d5a3e
-- title:
--   Definitions bundle OAIQ844VE497 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 130 declarations of OpenAI's Lean: 45 definitions and 85 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_122`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_158`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_169`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_175`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec27420_3653_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_112`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_31`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_33`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_34`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_37`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_41`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_43`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_44`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_45`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_46`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_47`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_49`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_50`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_52`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_53`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_54`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_56`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_57`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_58`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_59`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5068_1_60` and 5 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE490`, `OAIQ844VE491`, `OAIQ844VE492` and `OAIQ844VE493` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE502`, `OAIQ844VE503`, `OAIQ844VE504`, `OAIQ844VE506` and `OAIQ844VE507`.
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
theorem ec85815_4452_1_1389 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_51 ec85815_4452_1_1046 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec85815_4452_1_51) (Nat.mul n ec85815_4452_1_1046) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1381 P C f m ν t D ec85815_4452_1_51 ec85815_4452_1_1046

omit hf hc in
theorem ec85815_4452_1_1416 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) ec85815_4452_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_796) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_796 ec85815_4452_1_61 (ec85815_4452_1_1367 P C f m ν t D) (ec85815_4452_1_1372 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) ec85815_4452_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_774) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_774 ec85815_4452_1_51 (ec85815_4452_1_1361 P C f m ν t D) (ec85815_4452_1_1434 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec85815_4452_1_51) (Nat.mul (nat_lit 2) ec85815_4452_1_1046) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1389 P C f m ν t D (nat_lit 2) (ec85815_4452_1_1448 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_61 ec85815_4452_1_1065 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_123 ec85815_4452_1_61) (Nat.add ec85815_4452_1_1056 ec85815_4452_1_1065) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1385 P C f m ν t D ec85815_4452_1_123 ec85815_4452_1_61 ec85815_4452_1_1056 ec85815_4452_1_1065 (ec85815_4452_1_1483 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_123 ec85815_4452_1_61) (Nat.add ec85815_4452_1_1056 ec85815_4452_1_1065) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1506 P C f m ν t D (ec85815_4452_1_1416 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_108 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_675) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_675 (ec85815_4452_1_108 ν) (ec85815_4452_1_1354 P C f m ν t D) (ec85815_4452_1_1564 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_593 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_646) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_646 (ec85815_4452_1_593 m) (ec85815_4452_1_1352 P C f m ν t D) (ec85815_4452_1_1582 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_108 ν) ec85815_4452_1_1027 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_593 m) (ec85815_4452_1_108 ν)) (Nat.add ec85815_4452_1_1011 ec85815_4452_1_1027) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1385 P C f m ν t D (ec85815_4452_1_593 m) (ec85815_4452_1_108 ν) ec85815_4452_1_1011 ec85815_4452_1_1027 (ec85815_4452_1_1598 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_780 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_625) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_625 (ec85815_4452_1_780 f) (ec85815_4452_1_1347 P C f m ν t D) (ec85815_4452_1_1596 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_189 P C)) ec85815_4452_1_925 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_780 f) (ec85815_4452_1_189 P C))) (Nat.add ec85815_4452_1_1002 ec85815_4452_1_925) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1376 P C f m ν t D (ec85815_4452_1_780 f) (ec85815_4452_1_189 P C) ec85815_4452_1_1002 ec85815_4452_1_925 (ec85815_4452_1_1605 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_482 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_554) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_554 (ec85815_4452_1_482 f) (ec85815_4452_1_1341 P C f m ν t D) (ec85815_4452_1_1624 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_778 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_519) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_519 (ec85815_4452_1_778 m t) (ec85815_4452_1_1339 P C f m ν t D) (ec85815_4452_1_1630 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_778 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_519) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_519 (ec85815_4452_1_778 m t) (ec85815_4452_1_1339 P C f m ν t D) (ec85815_4452_1_1630 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_548 D) ec85815_4452_1_886 → @LE.le.{0} Real Real.instLE (ec85815_4452_1_778 m t) (ec85815_4452_1_548 D) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_978 ec85815_4452_1_886) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1384 P C f m ν t D (ec85815_4452_1_778 m t) (ec85815_4452_1_548 D) ec85815_4452_1_978 ec85815_4452_1_886 (ec85815_4452_1_1635 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1642 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_709 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_502) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_502 (ec85815_4452_1_709 m ν) (ec85815_4452_1_1335 P C f m ν t D) (ec85815_4452_1_1636 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_778 m t) ec85815_4452_1_980 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_709 m ν) (ec85815_4452_1_778 m t)) (Nat.add ec85815_4452_1_970 ec85815_4452_1_980) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1385 P C f m ν t D (ec85815_4452_1_709 m ν) (ec85815_4452_1_778 m t) ec85815_4452_1_970 ec85815_4452_1_980 (ec85815_4452_1_1642 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_593 m) (ec85815_4452_1_108 ν)) ec85815_4452_1_1169 → @Eq.{1} Real (ec85815_4452_1_709 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_593 m) (ec85815_4452_1_108 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_968 ec85815_4452_1_1169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D (ec85815_4452_1_709 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_593 m) (ec85815_4452_1_108 ν)) ec85815_4452_1_968 ec85815_4452_1_1169 (ec85815_4452_1_1640 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_1028 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_467) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_467 (ec85815_4452_1_1028 m ν t) (ec85815_4452_1_1305 P C f D) (ec85815_4452_1_1641 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_709 m ν) (ec85815_4452_1_778 m t)) ec85815_4452_1_1139 → @Eq.{1} Real (ec85815_4452_1_1028 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_709 m ν) (ec85815_4452_1_778 m t)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_955 ec85815_4452_1_1139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D (ec85815_4452_1_1028 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_709 m ν) (ec85815_4452_1_778 m t)) ec85815_4452_1_955 ec85815_4452_1_1139 (ec85815_4452_1_1648 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_44 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_449) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_449 (ec85815_4452_1_44 D) (ec85815_4452_1_1303 P C f D) (ec85815_4452_1_1649 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_51 ec85815_4452_1_1046 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_44 D) ec85815_4452_1_51) (Nat.add ec85815_4452_1_951 ec85815_4452_1_1046) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1385 P C f m ν t D (ec85815_4452_1_44 D) ec85815_4452_1_51 ec85815_4452_1_951 ec85815_4452_1_1046 (ec85815_4452_1_1661 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_873 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_434) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_434 (ec85815_4452_1_873 P C f) (ec85815_4452_1_1265 P C f D) (ec85815_4452_1_1660 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_189 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_387 (ec85815_4452_1_189 P C) (ec85815_4452_1_1197 P C f D) (ec85815_4452_1_1674 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_189 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_387) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_387 (ec85815_4452_1_189 P C) (ec85815_4452_1_1197 P C f D) (ec85815_4452_1_1674 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_1028 m ν t) ec85815_4452_1_962 → @LT.lt.{0} Real Real.instLT (ec85815_4452_1_917 P C f D) (ec85815_4452_1_1028 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_933 ec85815_4452_1_962) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1377 P C f m ν t D (ec85815_4452_1_917 P C f D) (ec85815_4452_1_1028 m ν t) ec85815_4452_1_933 ec85815_4452_1_962 (ec85815_4452_1_1675 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_442 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_364) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_364 (ec85815_4452_1_442 f) (ec85815_4452_1_1171 P C f D) (ec85815_4452_1_1679 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_593 m) (ec85815_4452_1_108 ν)) (Nat.add ec85815_4452_1_1011 ec85815_4452_1_1027) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1600 P C f m ν t D (ec85815_4452_1_1584 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_189 P C) ec85815_4452_1_923 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_442 f) (ec85815_4452_1_189 P C)) (Nat.add ec85815_4452_1_914 ec85815_4452_1_923) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1385 P C f m ν t D (ec85815_4452_1_442 f) (ec85815_4452_1_189 P C) ec85815_4452_1_914 ec85815_4452_1_923 (ec85815_4452_1_1684 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_291 (ec85815_4452_1_1113 f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_291 (ec85815_4452_1_600 P C f) (ec85815_4452_1_1113 f D) (ec85815_4452_1_1685 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_600 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_291) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_291 (ec85815_4452_1_600 P C f) (ec85815_4452_1_1113 f D) (ec85815_4452_1_1685 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_267 (ec85815_4452_1_1096 f D) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_267 ec85815_4452_1_60 (ec85815_4452_1_1096 f D) (ec85815_4452_1_1690 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4452_1_60) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_267) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_267 ec85815_4452_1_60 (ec85815_4452_1_1096 f D) (ec85815_4452_1_1690 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_442 f) (ec85815_4452_1_189 P C)) ec85815_4452_1_1108 → @Eq.{1} Real (ec85815_4452_1_600 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_442 f) (ec85815_4452_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_904 ec85815_4452_1_1108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D (ec85815_4452_1_600 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_442 f) (ec85815_4452_1_189 P C)) ec85815_4452_1_904 ec85815_4452_1_1108 (ec85815_4452_1_1691 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_44 D) ec85815_4452_1_51) (Nat.add ec85815_4452_1_951 ec85815_4452_1_1046) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1668 P C f m ν t D (ec85815_4452_1_1448 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_548 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_174 (ec85815_4452_1_548 D) (ec85815_4452_1_1013 f) (ec85815_4452_1_1695 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D) ec85815_4452_1_174 (ec85815_4452_1_1013 f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1373 P C f m ν t D ec85815_4452_1_174 (ec85815_4452_1_548 D) (ec85815_4452_1_1013 f) (ec85815_4452_1_1695 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (ec85815_4452_1_548 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_4452_1_804 ec85815_4452_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1374 P C f m ν t D ec85815_4452_1_174 (ec85815_4452_1_548 D) (ec85815_4452_1_1013 f) (ec85815_4452_1_1695 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_123 ec85815_4452_1_61) ec85815_4452_1_1189 → @Eq.{1} Real ec85815_4452_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_123 ec85815_4452_1_61) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_890 ec85815_4452_1_1189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D ec85815_4452_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_123 ec85815_4452_1_61) ec85815_4452_1_890 ec85815_4452_1_1189 (ec85815_4452_1_1697 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2213444) ec85815_4452_1_804 (ec85815_4452_1_1368 P C f m ν t D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_4452_1_781 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4452_1_804 ec85815_4452_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1371 P C f m ν t D ec85815_4452_1_84 (ec85815_4452_1_781 f) ec85815_4452_1_651 (ec85815_4452_1_1703 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1710 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_44 D) ec85815_4452_1_51) ec85815_4452_1_1164 → @Eq.{1} Real (ec85815_4452_1_548 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_44 D) ec85815_4452_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_882 ec85815_4452_1_1164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1380 P C f m ν t D (ec85815_4452_1_548 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_44 D) ec85815_4452_1_51) ec85815_4452_1_882 ec85815_4452_1_1164 (ec85815_4452_1_1702 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1746 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real ec85815_4452_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec85815_4452_1_123 ec85815_4452_1_61) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_890 ec85815_4452_1_1189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1705 P C f m ν t D (ec85815_4452_1_1541 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_890 ec85815_4452_1_1189) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1746 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 20) (nat_lit 2) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit hf hc in
theorem ec85815_4452_1_1753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1228) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1228 Bool.false (nat_lit 12799) (ec85815_4452_1_1747 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1230 ec85815_4452_1_1309) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1230 ec85815_4452_1_1309 Bool.false Bool.false (ec85815_4452_1_1753 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1758 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_709 m ν) (ec85815_4452_1_778 m t)) (Nat.add ec85815_4452_1_970 ec85815_4452_1_980) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1646 P C f m ν t D (ec85815_4452_1_1637 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_780 f) (ec85815_4452_1_189 P C))) (Nat.add ec85815_4452_1_1002 ec85815_4452_1_925) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1609 P C f m ν t D (ec85815_4452_1_1680 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1765 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (ec85815_4452_1_873 P C f) ec85815_4452_1_941 → @Eq.{1} Real (ec85815_4452_1_873 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_780 f) (ec85815_4452_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1135 ec85815_4452_1_941) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1378 P C f m ν t D (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_780 f) (ec85815_4452_1_189 P C)) (ec85815_4452_1_873 P C f) ec85815_4452_1_1135 ec85815_4452_1_941 (ec85815_4452_1_1761 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LT.lt.{0} Real Real.instLT (ec85815_4452_1_917 P C f D) (ec85815_4452_1_1028 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_933 ec85815_4452_1_962) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1681 P C f m ν t D (ec85815_4452_1_1650 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1778 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_709 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_593 m) (ec85815_4452_1_108 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_968 ec85815_4452_1_1169) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1647 P C f m ν t D (ec85815_4452_1_1686 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1780 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (ec85815_4452_1_778 m t) (ec85815_4452_1_548 D) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_978 ec85815_4452_1_886) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1639 P C f m ν t D (ec85815_4452_1_1704 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1781 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4452_1_1375 P C f m ν t D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_442 f) (ec85815_4452_1_189 P C)) (Nat.add ec85815_4452_1_914 ec85815_4452_1_923) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1688 P C f m ν t D (ec85815_4452_1_1678 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1782 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_548 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_44 D) ec85815_4452_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_882 ec85815_4452_1_1164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1710 P C f m ν t D (ec85815_4452_1_1701 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_882 ec85815_4452_1_1164) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1782 P C f m ν t D ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_4452_1_530 D) D Bool.false (nat_lit 2) (nat_lit 1) (ec85815_4452_1_517 D) (@Eq.refl.{1} Bool Bool.true)).1 (ec85815_4452_1_1409 P D h))

omit hf hc in
theorem ec85815_4452_1_1784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1211) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1211 Bool.false (nat_lit 12799) (ec85815_4452_1_1783 P C f m ν t D h)

omit hf hc in
theorem ec85815_4452_1_1785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1183 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1213 ec85815_4452_1_1183) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1213 ec85815_4452_1_1183 Bool.false Bool.false (ec85815_4452_1_1784 P C f m ν t D h)

omit hf hc in
theorem ec85815_4452_1_1786 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_1028 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_709 m ν) (ec85815_4452_1_778 m t)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_955 ec85815_4452_1_1139) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1659 P C f m ν t D (ec85815_4452_1_1758 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1790 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_873 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_780 f) (ec85815_4452_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1135 ec85815_4452_1_941) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1765 P C f m ν t D (ec85815_4452_1_1670 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1135 ec85815_4452_1_941) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1790 P C f m ν t D ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec85815_4452_1_745 f) (ec85815_4452_1_119 P C)).2.2.2.2.2.2.2.2.2.2.1 (ec85815_4452_1_1419 P C f hf))

omit hf hc in
theorem ec85815_4452_1_1792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1203) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1203 Bool.false (nat_lit 12799) (ec85815_4452_1_1791 P C f m ν hf t D)

omit hf hc in
theorem ec85815_4452_1_1793 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1261 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1205 ec85815_4452_1_1261) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1205 ec85815_4452_1_1261 Bool.false Bool.true (ec85815_4452_1_1792 P C f m ν hf t D)

omit hf hc in
theorem ec85815_4452_1_1801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real), @Eq.{1} Real (ec85815_4452_1_600 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_4452_1_442 f) (ec85815_4452_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_904 ec85815_4452_1_1108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (t : Int) (D : Real) ↦ ec85815_4452_1_1698 P C f m ν t D (ec85815_4452_1_1781 P C f m ν t D)

omit hf hc in
theorem ec85815_4452_1_1802 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_904 ec85815_4452_1_1108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1801 P C f m ν t D ((ec85815_4452_1_515 P C f).2.2.2.2.2.2.2.2.2.2.1 (ec85815_4452_1_1209 P C f hf))

omit hf hc in
theorem ec85815_4452_1_1804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.mul (Nat.succ (nat_lit 12799)) ec85815_4452_1_1180) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) ↦ ec85815_4452_1_1379 P C f m ν t D ec85815_4452_1_1180 Bool.false (nat_lit 12799) (ec85815_4452_1_1802 P C f m ν hf t D)

omit hf hc in
theorem ec85815_4452_1_1813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1213 ec85815_4452_1_1183) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1785 P C f m ν t D h (ec85815_4452_1_1804 P C f m ν hf t D)

omit hf hc in
theorem ec85815_4452_1_1815 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1230 ec85815_4452_1_1309) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1757 P C f m ν t D (ec85815_4452_1_1813 P C f m ν hf t D h)

omit hf hc in
theorem ec85815_4452_1_1816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → ∀ (t : Int) (D : Real), @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) ec85815_4452_1_1342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4452_1_1375 P C f m ν t D) (Nat.add ec85815_4452_1_1343 ec85815_4452_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (t : Int) (D : Real) (h : @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 100) (@instOfNatAtLeastTwo.{0} Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 98) (instOfNatNat (nat_lit 98))))))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) D) ↦ ec85815_4452_1_1382 P C f m ν t D ec85815_4452_1_1343 ec85815_4452_1_1342 Bool.false Bool.false (ec85815_4452_1_1815 P C f m ν hf t D h)

omit hf hc in
theorem ec85815_5068_1_28 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5068_1_4 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5068_1_4 P) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5068_1_4 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5068_1_4 P) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5068_1_4 P) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_4 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5068_1_4 P) → @LE.le.{0} Real Real.instLE (ec85815_5068_1_4 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5068_1_4 P) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_5068_1_4 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_29

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_22

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_18

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_18

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_29

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_41 :
    Nat :=
  ec85815_5068_1_34 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_43 :
    Nat :=
  ec85815_5068_1_31 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_44 :
    Nat :=
  ec85815_5068_1_37 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_45 :
    Nat :=
  ec85815_5068_1_32 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_46 :
    Nat :=
  ec85815_5068_1_33 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_47 :
    Nat :=
  ec85815_5068_1_36 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_49 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5068_1_44

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_50 :
    Nat :=
  ec85815_5068_1_32 ec85815_5068_1_2

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_52 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec85815_5068_1_43

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_53 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5068_1_41

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_54 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5068_1_45

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_56 :
    Nat :=
  ec85815_5068_1_33 ec85815_5068_1_2

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_57 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_5068_1_47

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_58 :
    Nat :=
  ec85815_5068_1_34 ec85815_5068_1_8

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_59 :
    Nat :=
  ec85815_5068_1_37 ec85815_5068_1_6

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_60 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_5068_1_50

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_66 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec85815_5068_1_53

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_68 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec85815_5068_1_49

omit hf hc in
theorem ec85815_5068_1_73 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5068_1_24 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5068_1_24 P) ec85815_5068_1_25)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5068_1_24 P) ec85815_5068_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec85815_5068_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5068_1_24 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec85815_5068_1_24 P) → @LE.le.{0} Real Real.instLE (ec85815_5068_1_24 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5068_1_24 P) ec85815_5068_1_25) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_5068_1_24 P) ec85815_5068_1_25 (@Eq.refl.{1} Bool Bool.true)).2

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_79 :
    Nat :=
  Nat.add ec85815_5068_1_57 ec85815_5068_1_58

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_81 :
    Nat :=
  Nat.add ec85815_5068_1_52 ec85815_5068_1_59

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_83 :
    Nat :=
  Nat.add ec85815_5068_1_46 ec85815_5068_1_60

omit hf hc in
theorem ec85815_5068_1_110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast ec85815_5068_1_93) (@Nat.cast.{0} Real Real.instNatCast (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec85815_5068_1_93 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.scale_bounds P).1

omit hf hc in
@[reducible] noncomputable def ec85815_5068_1_112 :
    Nat :=
  Nat.add ec85815_5068_1_54 ec85815_5068_1_83

omit hf hc in
theorem ec85815_5068_1_134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec85815_5068_1_82 (ec85815_5068_1_91 P)) (ec85815_5068_1_91 P) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5068_1_82 (ec85815_5068_1_91 P) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit hf hc in
theorem ec85815_5068_1_135 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127 ec85815_5068_1_29 ec85815_5068_1_127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127

omit hf hc in
theorem ec85815_5068_1_136 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127

omit hf hc in
theorem ec85815_5068_1_139 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_29 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127

omit hf hc in
theorem ec85815_5068_1_142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_5068_1_140 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5068_1_140 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec85815_5068_1_140 P)

omit hf hc in
theorem ec85815_5068_1_194 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5068_1_22 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f)

omit hf hc in
theorem ec85815_5068_1_196 :
    ∀ (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_22 d) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f)

omit hf hc in
theorem ec85815_5068_1_197 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f) ec85815_5068_1_22 (ec85815_5068_1_183 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f)

omit hf hc in
theorem ec85815_5068_1_200 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_195 f) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_5068_1_195 f)

omit hf hc in
theorem ec85815_5068_1_203 :
    ∀ (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5068_1_195 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5068_1_195 f)

omit hf hc in
theorem ec85815_5068_1_237 :
    ∀ (f : Real) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_195 f) ec85815_5068_1_54 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_195 f) ec85815_5068_1_83 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5068_1_195 f) (Nat.add ec85815_5068_1_54 ec85815_5068_1_83) (Bool.or s t) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5068_1_195 f) ec85815_5068_1_54 ec85815_5068_1_83

omit hf hc in
theorem ec85815_5068_1_246 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127 ec85815_5068_1_6 ec85815_5068_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec85815_5068_1_29 ec85815_5068_1_127 ec85815_5068_1_6 ec85815_5068_1_106 ec85815_5068_1_63 ec85815_5068_1_135

omit hf hc in
theorem ec85815_5068_1_249 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5068_1_18 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f)

omit hf hc in
theorem ec85815_5068_1_250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f) ec85815_5068_1_18 (ec85815_5068_1_243 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec85815_5068_1_18 (ec85815_5068_1_243 P f)

omit hf hc in
theorem ec85815_5068_1_302 :
    ∀ (f : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f) ec85815_5068_1_2 (ec85815_5068_1_98 f) :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec85815_5068_1_22 (ec85815_5068_1_183 f) ec85815_5068_1_2 (ec85815_5068_1_132 f) (ec85815_5068_1_98 f) (ec85815_5068_1_197 f)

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
@[reducible] noncomputable def ec27420_3653_1_104 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_1

omit hy in
@[reducible] noncomputable def ec27420_3653_1_113 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_28

omit hy in
@[reducible] noncomputable def ec27420_3653_1_122 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_34

omit hy in
@[reducible] noncomputable def ec27420_3653_1_127 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_43

omit hy in
@[reducible] noncomputable def ec27420_3653_1_131 :
    Nat :=
  Nat.mul (nat_lit 256) ec27420_3653_1_127

omit hy in
@[reducible] noncomputable def ec27420_3653_1_155 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_76

omit hy in
@[reducible] noncomputable def ec27420_3653_1_158 :
    Nat :=
  ec27420_3653_1_93 ec27420_3653_1_87

omit hy in
@[reducible] noncomputable def ec27420_3653_1_166 :
    Nat :=
  Nat.add ec27420_3653_1_109 ec27420_3653_1_113

omit hy in
@[reducible] noncomputable def ec27420_3653_1_169 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 589823999)) ec27420_3653_1_166

omit hy in
@[reducible] noncomputable def ec27420_3653_1_171 :
    Nat :=
  Nat.add ec27420_3653_1_115 ec27420_3653_1_131

omit hy in
@[reducible] noncomputable def ec27420_3653_1_172 :
    Nat :=
  Nat.add ec27420_3653_1_132 ec27420_3653_1_122

omit hy in
@[reducible] noncomputable def ec27420_3653_1_173 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2303999)) ec27420_3653_1_171

omit hy in
@[reducible] noncomputable def ec27420_3653_1_175 :
    Nat :=
  ec27420_3653_1_5 ec27420_3653_1_172

omit hy in
@[reducible] noncomputable def ec27420_3653_1_178 :
    Nat :=
  Nat.add ec27420_3653_1_100 ec27420_3653_1_158

omit hy in
@[reducible] noncomputable def ec27420_3653_1_181 :
    Nat :=
  ec27420_3653_1_5 ec27420_3653_1_178

omit hy in
@[reducible] noncomputable def ec27420_3653_1_195 :
    Nat :=
  Nat.add ec27420_3653_1_170 ec27420_3653_1_104

omit hy in
@[reducible] noncomputable def ec27420_3653_1_196 :
    Nat :=
  ec27420_3653_1_5 ec27420_3653_1_195

omit hy in
@[reducible] noncomputable def ec27420_3653_1_211 :
    Nat :=
  Nat.add ec27420_3653_1_181 ec27420_3653_1_196

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


