-- Prove2me | Definitions.hex_a1.hex_15.Def_OAIQ844VE519
-- name    : OAIQ844VE519
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:36:36.644215+00:00
-- url     : https://prove2.me/theorems/a115c7a2-891c-51f6-9594-4a0ea4ad1128
-- title:
--   Definitions bundle OAIQ844VE519 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 224 declarations of OpenAI's Lean: 123 definitions and 101 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_604`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_628`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_654`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_4825_1_714`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1006`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1018`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1040`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1056`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1071`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1080`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1085`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1086`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1113`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1138`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1148`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1159`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1165`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1178`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1182`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1191`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1195`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1202`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1267`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1276`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1285`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1298`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1306`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1310`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1319`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1330`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1336` and 83 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE509`, `OAIQ844VE511`, `OAIQ844VE512`, `OAIQ844VE513`, `OAIQ844VE514`, `OAIQ844VE515` and `OAIQ844VE516` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE523`, `OAIQ844VE525` and `OAIQ844VE527`.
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
import Definitions.hex_00.hex_2d.Def_OAIQ844VE509
import Definitions.hex_98.hex_9b.Def_OAIQ844VE511
import Definitions.hex_dd.hex_5a.Def_OAIQ844VE512
import Definitions.hex_cb.hex_be.Def_OAIQ844VE513
import Definitions.hex_21.hex_41.Def_OAIQ844VE514
import Definitions.hex_df.hex_ab.Def_OAIQ844VE515
import Definitions.hex_99.hex_83.Def_OAIQ844VE516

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
@[reducible] noncomputable def ec85815_4825_1_604 :
    Nat :=
  Nat.add ec85815_4825_1_486 ec85815_4825_1_511

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_628 :
    Nat :=
  Nat.add ec85815_4825_1_493 ec85815_4825_1_604

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_654 :
    Nat :=
  Nat.add ec85815_4825_1_628 ec85815_4825_1_614

omit hf hc in
@[reducible] noncomputable def ec85815_4825_1_714 :
    Nat :=
  Nat.add ec85815_4825_1_654 ec85815_4825_1_681

omit hf hc in
theorem ec85815_4825_1_939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_493 ec85815_4825_1_604) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_493 ec85815_4825_1_604 Bool.false Bool.false (ec85815_4825_1_932 P f)

omit hf hc in
theorem ec85815_4825_1_946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_511 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_486 ec85815_4825_1_511) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_486 ec85815_4825_1_511 Bool.false Bool.false (ec85815_4825_1_935 P f)

omit hf hc in
theorem ec85815_4825_1_1048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 480043216400) ec85815_4825_1_292 (ec85815_4825_1_691 P C f)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_4825_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_4825_1_292 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_695 P C f (nat_lit 1) ec85815_4825_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 480043216400)) (ec85815_4825_1_1041 P C f)

omit hf hc in
theorem ec85815_4825_1_1053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec85815_4825_1_53) (Nat.mul (nat_lit 70) ec85815_4825_1_299) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_706 P C f ec85815_4825_1_53 ec85815_4825_1_299 (nat_lit 70) (ec85815_4825_1_1047 P C f)

omit hf hc in
theorem ec85815_4825_1_1054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_4825_1_53)) (Nat.mul (nat_lit 1000000) ec85815_4825_1_302) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_702 P C f ec85815_4825_1_53 ec85815_4825_1_302 (nat_lit 1000000) (ec85815_4825_1_1048 P C f)

omit hf hc in
theorem ec85815_4825_1_1059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add (nat_lit 0) ec85815_4825_1_299) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1058 P C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_4825_1_1060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_4825_1_697 P C f) ec85815_4825_1_177 ec85815_4825_1_336 → @Eq.{1} Real ec85815_4825_1_177 ec85815_4825_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_308 ec85815_4825_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_707 P C f ec85815_4825_1_74 ec85815_4825_1_177 ec85815_4825_1_308 ec85815_4825_1_336 (ec85815_4825_1_1054 P C f)

omit hf hc in
theorem ec85815_4825_1_1062 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 119999821289)) ec85815_4825_1_312) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_312 Bool.true (nat_lit 119999821289) (ec85815_4825_1_1059 P C f)

omit hf hc in
theorem ec85815_4825_1_1067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_473 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_327 ec85815_4825_1_473) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_327 ec85815_4825_1_473 Bool.true Bool.true (ec85815_4825_1_1062 P C f)

omit hf hc in
theorem ec85815_4825_1_1101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.mul (Nat.succ (nat_lit 12859130118143999)) ec85815_4825_1_505) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_677 P f ec85815_4825_1_505 Bool.false (nat_lit 12859130118143999) (ec85815_4825_1_1100 P f)

omit hf hc in
theorem ec85815_4825_1_1139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real ec85815_4825_1_177 ec85815_4825_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_308 ec85815_4825_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1060 P C f (ec85815_4825_1_1024 P C f)

omit hf hc in
theorem ec85815_4825_1_1140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_308 ec85815_4825_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1139 P C f ec85815_4825_1_289

omit hf hc in
theorem ec85815_4825_1_1144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 119999)) ec85815_4825_1_470) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_470 Bool.false (nat_lit 119999) (ec85815_4825_1_1140 P C f)

omit hf hc in
theorem ec85815_4825_1_1146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT ec85815_4825_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec85815_4825_1_53) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_335 ec85815_4825_1_310) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1052 P C f (ec85815_4825_1_1053 P C f)

omit hf hc in
theorem ec85815_4825_1_1147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_335 ec85815_4825_1_310) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1146 P C f OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit hf hc in
theorem ec85815_4825_1_1150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_495 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_474 ec85815_4825_1_495) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_474 ec85815_4825_1_495 Bool.false Bool.false (ec85815_4825_1_1144 P C f)

omit hf hc in
theorem ec85815_4825_1_1152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.mul (Nat.succ (nat_lit 2552)) ec85815_4825_1_468) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_705 P C f ec85815_4825_1_468 Bool.true (nat_lit 2552) (ec85815_4825_1_1147 P C f)

omit hf hc in
theorem ec85815_4825_1_1157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_486 ec85815_4825_1_511) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_946 P f (ec85815_4825_1_1101 P f)

omit hf hc in
theorem ec85815_4825_1_1170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_493 ec85815_4825_1_604) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_939 P f (ec85815_4825_1_1157 P f)

omit hf hc in
theorem ec85815_4825_1_1171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_614 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_628 ec85815_4825_1_614) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_628 ec85815_4825_1_614 Bool.false Bool.false (ec85815_4825_1_1170 P f)

omit hf hc in
theorem ec85815_4825_1_1176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_327 ec85815_4825_1_473) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1067 P C f (ec85815_4825_1_1152 P C f)

omit hf hc in
theorem ec85815_4825_1_1184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_474 ec85815_4825_1_495) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1150 P C f (ec85815_4825_1_1116 P C f)

omit hf hc in
theorem ec85815_4825_1_1189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_480 ec85815_4825_1_547) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1138 P C f (ec85815_4825_1_1176 P C f)

omit hf hc in
theorem ec85815_4825_1_1190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) ec85815_4825_1_623 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_609 ec85815_4825_1_623) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_699 P C f ec85815_4825_1_609 ec85815_4825_1_623 Bool.true Bool.false (ec85815_4825_1_1189 P C f)

omit hf hc in
theorem ec85815_4825_1_1191 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_628 ec85815_4825_1_614) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_1171 P f (ec85815_4825_1_1172 P f)

omit hf hc in
theorem ec85815_4825_1_1192 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_697 P C f) (Nat.add ec85815_4825_1_485 ec85815_4825_1_594) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_4825_1_1133 P C f (ec85815_4825_1_1184 P C f)

omit hf hc in
theorem ec85815_4825_1_1193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) ec85815_4825_1_681 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_654 ec85815_4825_1_681) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) ↦ ec85815_4825_1_673 P f ec85815_4825_1_654 ec85815_4825_1_681 Bool.false Bool.true (ec85815_4825_1_1191 P f)

omit hf hc in
theorem ec85815_4825_1_1198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_4825_1_668 P f) (Nat.add ec85815_4825_1_654 ec85815_4825_1_681) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_4825_1_1193 P f (ec85815_4825_1_1186 P f hf)

omit hf hc in
theorem ec85815_4825_1_1204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → Not (@LE.le.{0} Real Real.instLE (ec85815_4825_1_192 P) (ec85815_4825_1_186 P f)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_4825_1_192 P) (ec85815_4825_1_186 P f))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2606355472304291448) ec85815_4825_1_249 (ec85815_4825_1_661 P f) (Nat.add ec85815_4825_1_711 ec85815_4825_1_714) (ec85815_4825_1_1203 P f ec85815_4825_1_711 ec85815_4825_1_714 Bool.true Bool.true (ec85815_4825_1_1203 P f ec85815_4825_1_649 ec85815_4825_1_660 Bool.true Bool.false (ec85815_4825_1_1154 P f hf (ec85815_4825_1_1013 P f (ec85815_4825_1_1203 P f ec85815_4825_1_472 ec85815_4825_1_487 Bool.true Bool.false (ec85815_4825_1_973 P f (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec85815_4825_1_192 P) (ec85815_4825_1_186 P f) h)) (ec85815_4825_1_962 P f)))) (ec85815_4825_1_1183 P f)) (ec85815_4825_1_1198 P f hf)) (@Eq.refl.{1} Bool Bool.true)

omit hf hc in
theorem ec85815_4825_1_1205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (ec85815_4825_1_192 P) (ec85815_4825_1_186 P f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec85815_4825_1_192 P) (ec85815_4825_1_186 P f)) (ec85815_4825_1_1204 P f hf)

omit hf hc in
theorem ec85815_4825_1_1206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (ec85815_4825_1_186 P f)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.price m ν t) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (ec85815_4825_1_186 P f)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) ↦ @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.price_bound P C f m ν hf hc t (ec85815_4825_1_186 P f) (ec85815_4825_1_1205 P f hf)

omit hf hc in
theorem ec85815_4825_1_1207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.price m ν t) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@OfNat.ofNat.{0} Real (nat_lit 1000) (@instOfNatAtLeastTwo.{0} Real (nat_lit 1000) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 999) (instOfNatNat (nat_lit 999))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 998) (instOfNatNat (nat_lit 998))))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup.q P C))) (ec85815_4825_1_186 P f)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) ↦ ec85815_4825_1_1206 P C f m ν hf hc t ht

omit hf hc in
theorem ec85815_4825_1_1208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (t : Int), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec85815_4825_1_409 P C f) (ec85815_4825_1_206 P C f) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.price m ν t) (ec85815_4825_1_206 P C f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (t : Int) (ht : @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast t)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) f (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)))) ↦ @LE.le.trans.{0} Real Real.instPreorder (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.price m ν t) (ec85815_4825_1_409 P C f) (ec85815_4825_1_206 P C f) (ec85815_4825_1_1207 P C f m ν hf hc t ht)

omit hf hc in
theorem ec85815_5235_1_281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5235_1_90 P))) (Nat.mul (nat_lit 65536) ec85815_5235_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_259 P m i (ec85815_5235_1_90 P) ec85815_5235_1_150 (nat_lit 65536) (ec85815_5235_1_276 P m i)

omit hf hc in
theorem ec85815_5235_1_286 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_88 P) ec85815_5235_1_37) ec85815_5235_1_171 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5235_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_88 P) ec85815_5235_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_154 ec85815_5235_1_171) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_261 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5235_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_88 P) ec85815_5235_1_37) ec85815_5235_1_154 ec85815_5235_1_171 (ec85815_5235_1_281 P m i)

omit hf hc in
theorem ec85815_5235_1_315 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5235_1_252 P m i) (ec85815_5235_1_90 P) ec85815_5235_1_151 → @Eq.{1} Real (ec85815_5235_1_90 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_82 P) (ec85815_5235_1_10 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_203 ec85815_5235_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_262 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_82 P) (ec85815_5235_1_10 P)) (ec85815_5235_1_90 P) ec85815_5235_1_203 ec85815_5235_1_151 (ec85815_5235_1_309 P m i)

omit hf hc in
theorem ec85815_5235_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Eq.{1} Real (ec85815_5235_1_90 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_82 P) (ec85815_5235_1_10 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_203 ec85815_5235_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_315 P m i (ec85815_5235_1_278 P m i)

omit hf hc in
theorem ec85815_5235_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_203 ec85815_5235_1_151) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_376 P m i ((ec85815_5235_1_84 P).2.2.2.2.2.2.2.2.2.2.1 (ec85815_5235_1_182 P))

omit hf hc in
theorem ec85815_5235_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5235_1_215) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_215 Bool.false (nat_lit 65535) (ec85815_5235_1_379 P m i)

omit hf hc in
theorem ec85815_5235_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_210 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_216 ec85815_5235_1_210) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_216 ec85815_5235_1_210 Bool.false Bool.true (ec85815_5235_1_387 P m i)

omit hf hc in
theorem ec85815_5235_1_434 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_103 ec85815_5235_1_108) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_433 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_5235_1_64 (ec85815_5235_1_22 P) (ec85815_5235_1_67 P) ec85815_5235_1_265)

omit hf hc in
theorem ec85815_5235_1_437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.mul (Nat.succ (nat_lit 12369505753497599)) ec85815_5235_1_165) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_253 P m i ec85815_5235_1_165 Bool.false (nat_lit 12369505753497599) (ec85815_5235_1_434 P m i)

omit hf hc in
theorem ec85815_5235_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5235_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5235_1_88 P) ec85815_5235_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_154 ec85815_5235_1_171) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_286 P m i (ec85815_5235_1_429 P m i)

omit hf hc in
theorem ec85815_5235_1_445 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_154 ec85815_5235_1_171) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_444 P m i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_5235_1_88 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5235_1_88 P) (ec85815_5235_1_182 P)))

omit hf hc in
theorem ec85815_5235_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_216 ec85815_5235_1_210) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_392 P m i (ec85815_5235_1_445 P m i)

omit hf hc in
theorem ec85815_5235_1_456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_185 ec85815_5235_1_166) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_415 P m i (ec85815_5235_1_437 P m i)

omit hf hc in
theorem ec85815_5235_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_195 ec85815_5235_1_214) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_401 P m i (ec85815_5235_1_456 P m i)

omit hf hc in
theorem ec85815_5235_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_230 ec85815_5235_1_228) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_465 P m i (ec85815_5235_1_460 P m i)

omit hf hc in
theorem ec85815_5235_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) ec85815_5235_1_263 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5235_1_252 P m i) (Nat.add ec85815_5235_1_244 ec85815_5235_1_263) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (m : Nat) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5235_1_257 P m i ec85815_5235_1_244 ec85815_5235_1_263 Bool.false Bool.true (ec85815_5235_1_466 P m i)

omit hf hc in
theorem ec85815_5235_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν → ∀ (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P) → Not (@LE.le.{0} Nat instLENat m (ec85815_5235_1_5 P i)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (m ν : Nat) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) (hc : @OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Count P C f m ν) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (hi : @Ne.{1} (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.star P)) (h : Not (@LE.le.{0} Nat instLENat m (ec85815_5235_1_5 P i))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 2507115855767621640) ec85815_5235_1_94 (ec85815_5235_1_246 P m i) (Nat.add ec85815_5235_1_266 ec85815_5235_1_267) (ec85815_5235_1_470 P m i ec85815_5235_1_266 ec85815_5235_1_267 Bool.true Bool.true (ec85815_5235_1_470 P m i ec85815_5235_1_241 ec85815_5235_1_247 Bool.true Bool.false (ec85815_5235_1_470 P m i ec85815_5235_1_220 ec85815_5235_1_229 Bool.true Bool.false (ec85815_5235_1_470 P m i ec85815_5235_1_188 ec85815_5235_1_201 Bool.false Bool.true (ec85815_5235_1_394 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5235_1_12 m) (ec85815_5235_1_73 P) (@And.right (@LT.lt.{0} Nat instLTNat ec85815_5235_1_21 ν) (@LE.le.{0} Real Real.instLE (ec85815_5235_1_12 m) (ec85815_5235_1_73 P)) (@And.right (@LT.lt.{0} Nat instLTNat ec85815_5235_1_21 m) (And (@LT.lt.{0} Nat instLTNat ec85815_5235_1_21 ν) (@LE.le.{0} Real Real.instLE (ec85815_5235_1_12 m) (ec85815_5235_1_73 P))) (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.size P C f m ν hf hc))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5235_1_469 P i) (ec85815_5235_1_12 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec85815_5235_1_468 P i)).1 (ec85815_5235_1_471 P m i h)))) (ec85815_5235_1_454 P m i)) (ec85815_5235_1_459 P m i hi)) (ec85815_5235_1_463 P m i)) (ec85815_5235_1_467 P m i (ec85815_5235_1_462 P m i (ec85815_5235_1_470 P m i ec85815_5235_1_175 ec85815_5235_1_231 Bool.true Bool.true (ec85815_5235_1_420 P m i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec85815_5235_1_469 P i) (ec85815_5235_1_12 m) (ec85815_5235_1_471 P m i h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5235_1_36 (ec85815_5235_1_469 P i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec85815_5235_1_36 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec85815_5235_1_36 ec85815_5235_1_30 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec85815_5235_1_21))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec85815_5235_1_21 (ec85815_5235_1_468 P i) (ec85815_5235_1_13 P i hi).1).1))) (ec85815_5235_1_455 P m i))))) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma large_p1 {i : Label P} (hi : i ≠ P.star) :
    m ≤ P.prime i := by
  exact (@Classical.byContradiction (@LE.le Nat instLENat m (ec85815_5235_1_5 P i)) (ec85815_5235_1_472 P C f m ν hf hc i hi))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_310 :
    Nat :=
  Nat.mul (nat_lit 269104000) ec85815_5526_1_272

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_489 :
    Nat :=
  Nat.add ec85815_5526_1_234 ec85815_5526_1_251

omit hf hc in
theorem ec85815_5526_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_5526_1_633 P))) (ec85815_5526_1_633 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_659 P).2

omit hf hc in
theorem ec85815_5526_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec85815_5526_1_671 P))) (ec85815_5526_1_671 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_688 P).2

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_774 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_779 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_786 :
    Nat :=
  ec85815_5526_1_779 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_791 :
    Nat :=
  ec85815_5526_1_774 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_817 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_791

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_822 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_6

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_827 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_6

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_831 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_827

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_834 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_5526_1_827

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_839 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_5526_1_822

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_840 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_102

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_847 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_102

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_863 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_869 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_159

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_874 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 170078372138921983)) ec85815_5526_1_831

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_883 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_863

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_884 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_256

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_886 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_256

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_893 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_5526_1_869

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_900 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_308

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_902 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_886

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_909 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_308

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_913 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_884

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_921 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_400

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_926 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_400

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_950 :
    Nat :=
  Nat.mul (nat_lit 360) ec85815_5526_1_926

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_960 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_926

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_969 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_444

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_979 :
    Nat :=
  Nat.mul (nat_lit 10000) ec85815_5526_1_921

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_981 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_444

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1006 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_477

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1018 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_477

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1033 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_498

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1040 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_498

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1056 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_521

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1062 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5526_1_1033

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1071 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_521

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1080 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_541

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1085 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_5526_1_1056

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1086 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_541

omit hf hc in
theorem ec85815_5526_1_1097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_620 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5526_1_620 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec85815_5526_1_59 P) (ec85815_5526_1_627 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1104 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_569

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1113 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_569

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1123 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_591

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1125 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_591

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1136 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_622

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1137 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_622

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1138 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5526_1_1125

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1147 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_651

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1148 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_651

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1159 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_674

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1165 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_674

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1178 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_699

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1182 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_699

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1191 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_726

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1195 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_726

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1202 :
    Nat :=
  ec85815_5526_1_774 ec85815_5526_1_734

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1205 :
    Nat :=
  ec85815_5526_1_779 ec85815_5526_1_734

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1267 :
    Nat :=
  Nat.add ec85815_5526_1_869 ec85815_5526_1_786

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1276 :
    Nat :=
  Nat.add ec85815_5526_1_817 ec85815_5526_1_840

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1285 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74526260723711999)) ec85815_5526_1_1267

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1298 :
    Nat :=
  Nat.add ec85815_5526_1_839 ec85815_5526_1_883

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1306 :
    Nat :=
  Nat.add ec85815_5526_1_900 ec85815_5526_1_834

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1310 :
    Nat :=
  Nat.add ec85815_5526_1_902 ec85815_5526_1_847

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1319 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2474504750591999)) ec85815_5526_1_1298

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1330 :
    Nat :=
  ec85815_5526_1_29 ec85815_5526_1_1310

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1336 :
    Nat :=
  Nat.add ec85815_5526_1_981 ec85815_5526_1_834

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1338 :
    Nat :=
  Nat.add ec85815_5526_1_893 ec85815_5526_1_913

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1352 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 291118205951999)) ec85815_5526_1_1338

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1373 :
    Nat :=
  Nat.add ec85815_5526_1_909 ec85815_5526_1_926

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1388 :
    Nat :=
  ec85815_5526_1_5 ec85815_5526_1_1373

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1408 :
    Nat :=
  Nat.add ec85815_5526_1_969 ec85815_5526_1_1018

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1410 :
    Nat :=
  Nat.add ec85815_5526_1_1006 ec85815_5526_1_960

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1435 :
    Nat :=
  Nat.add ec85815_5526_1_979 ec85815_5526_1_1104

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1446 :
    Nat :=
  Nat.add ec85815_5526_1_1085 ec85815_5526_1_1040

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1449 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1435

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1459 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41403478179839)) ec85815_5526_1_1446

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1470 :
    Nat :=
  Nat.add ec85815_5526_1_1113 ec85815_5526_1_1080

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1473 :
    Nat :=
  Nat.add ec85815_5526_1_950 ec85815_5526_1_1165

omit hf hc in
theorem ec85815_5526_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_706 P).1 (ec85815_5526_1_665 P).1 (ec85815_5526_1_1094 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1485 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1470

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1486 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1473

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1498 :
    Nat :=
  Nat.add ec85815_5526_1_1086 ec85815_5526_1_1148

omit hf hc in
theorem ec85815_5526_1_1501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_689 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false f) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5526_1_689 P) f (ec85815_5526_1_1117 P f hf) (ec85815_5526_1_695 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1508 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1498

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1509 :
    Nat :=
  Nat.add ec85815_5526_1_1191 ec85815_5526_1_1071

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1512 :
    Nat :=
  Nat.add ec85815_5526_1_1137 ec85815_5526_1_1147

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1516 :
    Nat :=
  ec85815_5526_1_29 ec85815_5526_1_1509

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1517 :
    Nat :=
  Nat.add ec85815_5526_1_1159 ec85815_5526_1_1136

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1523 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1517

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1536 :
    Nat :=
  Nat.add ec85815_5526_1_1178 ec85815_5526_1_1195

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1541 :
    Nat :=
  Nat.add ec85815_5526_1_1202 ec85815_5526_1_1182

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1543 :
    Nat :=
  ec85815_5526_1_29 ec85815_5526_1_1536

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1547 :
    Nat :=
  ec85815_5526_1_29 ec85815_5526_1_1541

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1553 :
    Nat :=
  Nat.add ec85815_5526_1_1062 ec85815_5526_1_1306

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1564 :
    Nat :=
  ec85815_5526_1_5 ec85815_5526_1_1553

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1579 :
    Nat :=
  Nat.add ec85815_5526_1_1276 ec85815_5526_1_1205

omit hf hc in
theorem ec85815_5526_1_1586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_655 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_655 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_710 P).2.2.2.2.2.2.2.2.2.2.1 (ec85815_5526_1_1484 P)

omit hf hc in
theorem ec85815_5526_1_1587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec85815_5526_1_656 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_656 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_706 P).2.2.2.2.2.2.2.2.2.2.1 (ec85815_5526_1_1477 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1588 :
    Nat :=
  Nat.add ec85815_5526_1_1138 ec85815_5526_1_1336

omit hf hc in
theorem ec85815_5526_1_1592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_760 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_760 P) (ec85815_5526_1_1477 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1595 :
    Nat :=
  ec85815_5526_1_29 ec85815_5526_1_1579

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1633 :
    Nat :=
  Nat.add ec85815_5526_1_1285 ec85815_5526_1_1330

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1668 :
    Nat :=
  Nat.add ec85815_5526_1_1512 ec85815_5526_1_1123

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1675 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1668

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1690 :
    Nat :=
  Nat.add ec85815_5526_1_1588 ec85815_5526_1_874

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1695 :
    Nat :=
  Nat.add ec85815_5526_1_1388 ec85815_5526_1_1408

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1739 :
    Nat :=
  Nat.add ec85815_5526_1_1459 ec85815_5526_1_1485

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1750 :
    Nat :=
  Nat.add ec85815_5526_1_1449 ec85815_5526_1_1523

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1760 :
    Nat :=
  Nat.add ec85815_5526_1_1486 ec85815_5526_1_1547

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1767 :
    Nat :=
  Nat.add ec85815_5526_1_1543 ec85815_5526_1_1508

omit hf hc in
theorem ec85815_5526_1_1776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P) ec85815_5526_1_153 ec85815_5526_1_896 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1350 P ec85815_5526_1_153 (ec85815_5526_1_708 P) ec85815_5526_1_896 (ec85815_5526_1_1356 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1792 :
    Nat :=
  Nat.add ec85815_5526_1_1319 ec85815_5526_1_1695

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1808 :
    Nat :=
  Nat.add ec85815_5526_1_1516 ec85815_5526_1_1675

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1811 :
    Nat :=
  Nat.add ec85815_5526_1_1595 ec85815_5526_1_1633

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1817 :
    Nat :=
  Nat.add ec85815_5526_1_1410 ec85815_5526_1_1750

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1824 :
    Nat :=
  Nat.add ec85815_5526_1_1352 ec85815_5526_1_1767

omit hf hc in
theorem ec85815_5526_1_1845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P) ec85815_5526_1_89 ec85815_5526_1_554 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1350 P ec85815_5526_1_89 ec85815_5526_1_519 ec85815_5526_1_554 (ec85815_5526_1_1776 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1865 :
    Nat :=
  Nat.add ec85815_5526_1_1564 ec85815_5526_1_1808

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1873 :
    Nat :=
  Nat.add ec85815_5526_1_1690 ec85815_5526_1_1792

omit hf hc in
theorem ec85815_5526_1_1881 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P) ec85815_5526_1_52 ec85815_5526_1_346 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1350 P ec85815_5526_1_52 ec85815_5526_1_204 ec85815_5526_1_346 (ec85815_5526_1_1845 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1893 :
    Nat :=
  Nat.add ec85815_5526_1_1739 ec85815_5526_1_1817

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1897 :
    Nat :=
  Nat.add ec85815_5526_1_1760 ec85815_5526_1_1811

omit hf hc in
theorem ec85815_5526_1_1904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P)) ec85815_5526_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_257 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1353 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 85774360)) (ec85815_5526_1_1881 P)

omit hf hc in
theorem ec85815_5526_1_1924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)

omit hf hc in
theorem ec85815_5526_1_1925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)

omit hf hc in
theorem ec85815_5526_1_1926 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2517561785331727992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2517561785331727992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2517561785331727992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)

omit hf hc in
theorem ec85815_5526_1_1927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P) ec85815_5526_1_762 (ec85815_5526_1_1919 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)

omit hf hc in
theorem ec85815_5526_1_1929 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_1928 P)

omit hf hc in
theorem ec85815_5526_1_1930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_5526_1_1928 P)

omit hf hc in
theorem ec85815_5526_1_1931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5526_1_1928 P)

omit hf hc in
theorem ec85815_5526_1_1932 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_1928 P)

omit hf hc in
theorem ec85815_5526_1_1933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_1928 P)

omit hf hc in
theorem ec85815_5526_1_1935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5526_1_1928 P)

omit hf hc in
theorem ec85815_5526_1_1936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_1928 P)

omit hf hc in
theorem ec85815_5526_1_1937 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_1928 P)

omit hf hc in
theorem ec85815_5526_1_1938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_1928 P)

omit hf hc in
theorem ec85815_5526_1_1946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_926 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul n ec85815_5526_1_926) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1936 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_926

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1953 :
    Nat :=
  Nat.add ec85815_5526_1_1824 ec85815_5526_1_1865

omit hf hc in
theorem ec85815_5526_1_1973 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1958 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5526_1_1958 P C f i)

omit hf hc in
theorem ec85815_5526_1_1989 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_5526_1_1980 P C f i)

omit hf hc in
theorem ec85815_5526_1_1999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_914 P C) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1980 P C f i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C) y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5526_1_1980 P C f i) (ec85815_5526_1_914 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2010 :
    Nat :=
  Nat.add ec85815_5526_1_1873 ec85815_5526_1_1893

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2069 :
    Nat :=
  Nat.add ec85815_5526_1_1897 ec85815_5526_1_1953

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_PaddedPath
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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
theorem ec27420_3653_1_278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_210 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_194 ec27420_3653_1_210) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_194 ec27420_3653_1_210 Bool.false Bool.false (ec27420_3653_1_271 P)

omit hy in
theorem ec27420_3653_1_338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_136 ec27420_3653_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_337 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec27420_3653_1_77 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec27420_3653_1_63 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec27420_3653_1_54 Bool.false (nat_lit 380) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 380)))))

omit hy in
theorem ec27420_3653_1_341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_183 ec27420_3653_1_187) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_183 ec27420_3653_1_187 Bool.false Bool.false (ec27420_3653_1_338 P)

omit hy in
theorem ec27420_3653_1_361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_115 ec27420_3653_1_131) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_360 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit hy in
theorem ec27420_3653_1_365 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.mul (Nat.succ (nat_lit 2303999)) ec27420_3653_1_171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_235 P ec27420_3653_1_171 Bool.false (nat_lit 2303999) (ec27420_3653_1_361 P)

omit hy in
theorem ec27420_3653_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_183 ec27420_3653_1_187) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_341 P (ec27420_3653_1_329 P)

omit hy in
theorem ec27420_3653_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_218 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_209 ec27420_3653_1_218) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_209 ec27420_3653_1_218 Bool.false Bool.false (ec27420_3653_1_375 P)

omit hy in
theorem ec27420_3653_1_377 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_204 ec27420_3653_1_111) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_348 P (ec27420_3653_1_336 P)

omit hy in
theorem ec27420_3653_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_205 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_208 ec27420_3653_1_205) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_208 ec27420_3653_1_205 Bool.true Bool.true (ec27420_3653_1_377 P)

omit hy in
theorem ec27420_3653_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_194 ec27420_3653_1_210) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_278 P (ec27420_3653_1_374 P)

omit hy in
theorem ec27420_3653_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_175 ec27420_3653_1_173) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_359 P (ec27420_3653_1_365 P)

omit hy in
theorem ec27420_3653_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_209 ec27420_3653_1_218) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_376 P (ec27420_3653_1_385 P)

omit hy in
theorem ec27420_3653_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_169 ec27420_3653_1_207) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_369 P (ec27420_3653_1_388 P)

omit hy in
theorem ec27420_3653_1_394 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_208 ec27420_3653_1_205) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_378 P (ec27420_3653_1_389 P)

omit hy in
theorem ec27420_3653_1_395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_220 ec27420_3653_1_226) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_220 ec27420_3653_1_226 Bool.true Bool.false (ec27420_3653_1_394 P)

omit hy in
theorem ec27420_3653_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_220 ec27420_3653_1_226) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_395 P (ec27420_3653_1_392 P)

omit hy in
theorem ec27420_3653_1_399 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_247 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_245 ec27420_3653_1_247) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_245 ec27420_3653_1_247 Bool.true Bool.true (ec27420_3653_1_398 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


