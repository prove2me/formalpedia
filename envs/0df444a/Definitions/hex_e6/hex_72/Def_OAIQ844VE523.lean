-- Prove2me | Definitions.hex_e6.hex_72.Def_OAIQ844VE523
-- name    : OAIQ844VE523
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T04:41:21.478858+00:00
-- url     : https://prove2.me/theorems/e6724409-5f65-55c7-ac0d-c1ed5f505123
-- title:
--   Definitions bundle OAIQ844VE523 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 200 declarations of OpenAI's Lean: 140 definitions and 60 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1004`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1011`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1013`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1015`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1021`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1029`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1037`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1044`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1049`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1058`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1072`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1079`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1081`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1082`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1083`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1087`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1105`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1114`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1116`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1121`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1128`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1129`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1131`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1132`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1152`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1155`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1181`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1185`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1188`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1190`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1209`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1216`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1223`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1227` and 100 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`EffectiveVojta_Obstruction_PaddedPath`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE517`, `OAIQ844VE518` and `OAIQ844VE519` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE532`, `OAIQ844VE533`, `OAIQ844VE534`, `OAIQ844VE535`, `OAIQ844VE536`, `OAIQ844VE537` and `OAIQ844VE538`.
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
import Definitions.hex_6b.hex_d2.Def_OAIQ844VE517
import Definitions.hex_e8.hex_f2.Def_OAIQ844VE518
import Definitions.hex_a1.hex_15.Def_OAIQ844VE519

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec85815_5526_1_940 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_948 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_923

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_966 :
    Nat :=
  ec85815_5526_1_940 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_980 :
    Nat :=
  ec85815_5526_1_948 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_986 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_998 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1004 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_966

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1011 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_37

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1013 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_5526_1_980

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1015 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_5526_1_966

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1021 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_37

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1029 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_1011

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1032 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_84

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1037 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_84

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1044 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_5526_1_1021

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1049 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15614216191)) ec85815_5526_1_1004

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1058 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_178

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1072 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_178

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1079 :
    Nat :=
  Nat.mul (nat_lit 350) ec85815_5526_1_1072

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1081 :
    Nat :=
  Nat.mul (nat_lit 9) ec85815_5526_1_1058

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1082 :
    Nat :=
  Nat.mul (nat_lit 399) ec85815_5526_1_1058

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1083 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_273

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1087 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_273

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1105 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5526_1_1083

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1109 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_319

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1114 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_254

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1116 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_319

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1121 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_5526_1_1109

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1128 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_392

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1129 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_392

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1131 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_443

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1132 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_443

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1152 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_462

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1155 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_462

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1157 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_502

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1164 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_502

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1181 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_524

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1185 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_524

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1188 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_552

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1190 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_552

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1204 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_583

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1209 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_583

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1214 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_598

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1216 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_598

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1223 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_626

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1227 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_626

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1236 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_646

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1238 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_646

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1241 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_675

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1243 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_675

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1258 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_698

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1260 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_698

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1269 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_723

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1274 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_723

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1279 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_744

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1284 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_744

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1291 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_764

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1293 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_764

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1296 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_789

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1297 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_789

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1308 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_826

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1313 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_826

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1321 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_836

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1324 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_836

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1331 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_860

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1335 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_860

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1341 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_890

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1346 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_890

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1348 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_1331

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1358 :
    Nat :=
  ec85815_5526_1_940 ec85815_5526_1_899

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1362 :
    Nat :=
  ec85815_5526_1_948 ec85815_5526_1_899

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1379 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_1362

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1386 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_1358

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1420 :
    Nat :=
  Nat.add ec85815_5526_1_1013 ec85815_5526_1_1029

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1421 :
    Nat :=
  Nat.add ec85815_5526_1_1037 ec85815_5526_1_1015

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1431 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 227174399)) ec85815_5526_1_1420

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1438 :
    Nat :=
  Nat.add ec85815_5526_1_1032 ec85815_5526_1_1072

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1453 :
    Nat :=
  ec85815_5526_1_27 ec85815_5526_1_1438

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1479 :
    Nat :=
  Nat.add ec85815_5526_1_1121 ec85815_5526_1_1087

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1496 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3801087)) ec85815_5526_1_1479

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1513 :
    Nat :=
  Nat.add ec85815_5526_1_1131 ec85815_5526_1_1155

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1532 :
    Nat :=
  Nat.add ec85815_5526_1_1214 ec85815_5526_1_1152

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1533 :
    Nat :=
  Nat.add ec85815_5526_1_1236 ec85815_5526_1_1128

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1534 :
    Nat :=
  Nat.add ec85815_5526_1_1185 ec85815_5526_1_1190

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1535 :
    Nat :=
  Nat.add ec85815_5526_1_1260 ec85815_5526_1_1081

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1539 :
    Nat :=
  Nat.add ec85815_5526_1_1274 ec85815_5526_1_1082

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1549 :
    Nat :=
  Nat.add ec85815_5526_1_1079 ec85815_5526_1_1293

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1551 :
    Nat :=
  Nat.add ec85815_5526_1_1132 ec85815_5526_1_1258

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1552 :
    Nat :=
  Nat.add ec85815_5526_1_1243 ec85815_5526_1_1157

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1555 :
    Nat :=
  Nat.add ec85815_5526_1_1021 ec85815_5526_1_1335

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1558 :
    Nat :=
  Nat.add ec85815_5526_1_1204 ec85815_5526_1_1227

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1562 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6841958399)) ec85815_5526_1_1555

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1565 :
    Nat :=
  Nat.add ec85815_5526_1_1308 ec85815_5526_1_1116

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1568 :
    Nat :=
  Nat.add ec85815_5526_1_1181 ec85815_5526_1_1269

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1570 :
    Nat :=
  ec85815_5526_1_17 ec85815_5526_1_1565

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1572 :
    Nat :=
  Nat.add ec85815_5526_1_1044 ec85815_5526_1_1386

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1580 :
    Nat :=
  Nat.add ec85815_5526_1_1279 ec85815_5526_1_1188

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1585 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26726399)) ec85815_5526_1_1572

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1590 :
    Nat :=
  Nat.add ec85815_5526_1_1238 ec85815_5526_1_1241

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1607 :
    Nat :=
  Nat.add ec85815_5526_1_1049 ec85815_5526_1_1431

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1611 :
    Nat :=
  Nat.add ec85815_5526_1_1105 ec85815_5526_1_1421

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1615 :
    Nat :=
  ec85815_5526_1_27 ec85815_5526_1_1611

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1621 :
    Nat :=
  Nat.add ec85815_5526_1_1291 ec85815_5526_1_1284

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1634 :
    Nat :=
  Nat.add ec85815_5526_1_1297 ec85815_5526_1_1313

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1638 :
    Nat :=
  Nat.add ec85815_5526_1_1324 ec85815_5526_1_1296

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1640 :
    Nat :=
  ec85815_5526_1_17 ec85815_5526_1_1634

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1645 :
    Nat :=
  ec85815_5526_1_17 ec85815_5526_1_1638

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1664 :
    Nat :=
  Nat.add ec85815_5526_1_1348 ec85815_5526_1_1341

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1666 :
    Nat :=
  Nat.add ec85815_5526_1_1129 ec85815_5526_1_1513

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1676 :
    Nat :=
  Nat.add ec85815_5526_1_1379 ec85815_5526_1_1346

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1680 :
    Nat :=
  ec85815_5526_1_17 ec85815_5526_1_1676

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1698 :
    Nat :=
  Nat.add ec85815_5526_1_1164 ec85815_5526_1_1534

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1704 :
    Nat :=
  Nat.add ec85815_5526_1_1532 ec85815_5526_1_1209

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1727 :
    Nat :=
  Nat.add ec85815_5526_1_1580 ec85815_5526_1_1216

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1730 :
    Nat :=
  Nat.add ec85815_5526_1_1223 ec85815_5526_1_1590

omit hf hc in
theorem ec85815_5526_1_1764 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_914 P C) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_914 P C) (ec85815_5526_1_1712 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1765 :
    Nat :=
  Nat.add ec85815_5526_1_1496 ec85815_5526_1_1551

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1781 :
    Nat :=
  Nat.add ec85815_5526_1_1535 ec85815_5526_1_1539

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1782 :
    Nat :=
  Nat.add ec85815_5526_1_1664 ec85815_5526_1_1321

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1784 :
    Nat :=
  ec85815_5526_1_17 ec85815_5526_1_1782

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1799 :
    Nat :=
  Nat.add ec85815_5526_1_1552 ec85815_5526_1_1607

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1802 :
    Nat :=
  Nat.add ec85815_5526_1_1621 ec85815_5526_1_1549

omit hf hc in
theorem ec85815_5526_1_1804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_914 P C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_5526_1_914 P C)).2.1 (ec85815_5526_1_1764 P C)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1807 :
    Nat :=
  Nat.add ec85815_5526_1_1615 ec85815_5526_1_1570

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1818 :
    Nat :=
  Nat.add ec85815_5526_1_1680 ec85815_5526_1_1585

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1821 :
    Nat :=
  Nat.add ec85815_5526_1_1558 ec85815_5526_1_1704

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1830 :
    Nat :=
  Nat.add ec85815_5526_1_1730 ec85815_5526_1_1533

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1833 :
    Nat :=
  Nat.add ec85815_5526_1_1453 ec85815_5526_1_1765

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1854 :
    Nat :=
  Nat.add ec85815_5526_1_1568 ec85815_5526_1_1781

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1855 :
    Nat :=
  Nat.add ec85815_5526_1_1698 ec85815_5526_1_1727

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1863 :
    Nat :=
  Nat.add ec85815_5526_1_1645 ec85815_5526_1_1784

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1874 :
    Nat :=
  Nat.add ec85815_5526_1_1562 ec85815_5526_1_1818

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1875 :
    Nat :=
  Nat.add ec85815_5526_1_1640 ec85815_5526_1_1807

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1902 :
    Nat :=
  Nat.add ec85815_5526_1_1666 ec85815_5526_1_1855

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1915 :
    Nat :=
  Nat.add ec85815_5526_1_1799 ec85815_5526_1_1833

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1923 :
    Nat :=
  Nat.add ec85815_5526_1_1821 ec85815_5526_1_1830

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1944 :
    Nat :=
  Nat.add ec85815_5526_1_1802 ec85815_5526_1_1863

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2006 :
    Nat :=
  Nat.add ec85815_5526_1_1874 ec85815_5526_1_1875

omit hf hc in
theorem ec85815_5526_1_2015 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_581 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec85815_5526_1_106 ec85815_5526_1_758 (Nat.add ec85815_5526_1_371 ec85815_5526_1_496) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_581 (nat_lit 0) (ec85815_5526_1_138 ec85815_5526_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec85815_5526_1_856) (ec85815_5526_1_855 ec85815_5526_1_36 ec85815_5526_1_581 ec85815_5526_1_339 ec85815_5526_1_852) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5526_1_856 ec85815_5526_1_371 ec85815_5526_1_496 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5526_1_856 ec85815_5526_1_262 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5526_1_856 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_134 (nat_lit 0) ec85815_5526_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec85815_5526_1_856) (ec85815_5526_1_857 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_5526_1_1483) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_5526_1_856 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec85815_5526_1_134) ec85815_5526_1_581 ec85815_5526_1_266 ec85815_5526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec85815_5526_1_856 ec85815_5526_1_134 ec85815_5526_1_176 (nat_lit 1000000) (ec85815_5526_1_855 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec85815_5526_1_1483)) (ec85815_5526_1_857 ec85815_5526_1_36 ec85815_5526_1_581 ec85815_5526_1_339 ec85815_5526_1_852) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec85815_5526_1_581 ec85815_5526_1_134 Bool.false (nat_lit 1000000) (nat_lit 0) ec85815_5526_1_540)))

omit hf hc in
theorem ec85815_5526_1_2021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_97 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_581 (ec85815_5526_1_97 P) ec85815_5526_1_2015 (ec85815_5526_1_600 P)

omit hf hc in
theorem ec85815_5526_1_2022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec85815_5526_1_581) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_97 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec85815_5526_1_581 (ec85815_5526_1_97 P) (ec85815_5526_1_600 P) ec85815_5526_1_2015

omit hf hc in
theorem ec85815_5526_1_2024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_97 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_38 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5526_1_97 P) (ec85815_5526_1_38 P) (ec85815_5526_1_34 P) (ec85815_5526_1_2021 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2025 :
    Nat :=
  Nat.add ec85815_5526_1_1854 ec85815_5526_1_1944

omit hf hc in
theorem ec85815_5526_1_2027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec85815_5526_1_38 P) ec85815_5526_1_94) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec85815_5526_1_429 P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_97 P) (ec85815_5526_1_38 P) (ec85815_5526_1_2021 P) (ec85815_5526_1_34 P))

omit hf hc in
theorem ec85815_5526_1_2028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_923 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)

omit hf hc in
theorem ec85815_5526_1_2029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 231127295876) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 231127295876) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 231127295876) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 231127295876) ec85815_5526_1_923 (ec85815_5526_1_2019 P C i)

omit hf hc in
theorem ec85815_5526_1_2043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_511 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec85815_5526_1_511 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_60 P) (ec85815_5526_1_2027 P)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2066 :
    Nat :=
  Nat.add ec85815_5526_1_1902 ec85815_5526_1_1923

omit hf hc in
theorem ec85815_5526_1_2079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_684 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_108 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 5))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_5526_1_684 P) (ec85815_5526_1_108 P) Bool.false (nat_lit 1) (nat_lit 5) (ec85815_5526_1_947 P) (@Eq.refl.{1} Bool Bool.true)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec85815_5526_1_121 (ec85815_5526_1_475 P) ec85815_5526_1_623 (ec85815_5526_1_108 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_182 (nat_lit 0) (ec85815_5526_1_1278 P) (ec85815_5526_1_577 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_5526_1_903 P Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_559 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec85815_5526_1_240 (ec85815_5526_1_577 P) (ec85815_5526_1_1059 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_511 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_2027 P) (ec85815_5526_1_60 P))) (ec85815_5526_1_1657 P)))

omit hf hc in
theorem ec85815_5526_1_2080 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec85815_5526_1_684 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_684 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec85815_5526_1_684 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec85815_5526_1_107 (ec85815_5526_1_862 P) (Nat.add ec85815_5526_1_258 ec85815_5526_1_501) (ec85815_5526_1_684 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_139 ec85815_5526_1_15) (nat_lit 0) (ec85815_5526_1_945 P ec85815_5526_1_15 (ec85815_5526_1_684 P) (ec85815_5526_1_295 P) (ec85815_5526_1_942 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5526_1_941 P)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_941 P) ec85815_5526_1_258 ec85815_5526_1_501 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_941 P) (ec85815_5526_1_108 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_187 (nat_lit 0) (ec85815_5526_1_946 P (nat_lit 1) (ec85815_5526_1_108 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec85815_5526_1_1540 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_5526_1_941 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec85815_5526_1_121 (ec85815_5526_1_475 P) ec85815_5526_1_623 (ec85815_5526_1_108 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_182 (nat_lit 0) (ec85815_5526_1_1278 P) (ec85815_5526_1_577 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec85815_5526_1_903 P Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_559 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec85815_5526_1_240 (ec85815_5526_1_577 P) (ec85815_5526_1_1059 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_511 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec85815_5526_1_368 P) (ec85815_5526_1_60 P))) (ec85815_5526_1_1657 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec85815_5526_1_941 P) (ec85815_5526_1_707 P) (ec85815_5526_1_108 P) ec85815_5526_1_311 ec85815_5526_1_156 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_941 P) (ec85815_5526_1_684 P) ec85815_5526_1_227 (nat_lit 5) (ec85815_5526_1_946 P ec85815_5526_1_15 (ec85815_5526_1_684 P) (ec85815_5526_1_295 P) (ec85815_5526_1_942 P))) (ec85815_5526_1_945 P (nat_lit 1) (ec85815_5526_1_108 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec85815_5526_1_1540 P)) (ec85815_5526_1_1302 P))))

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2097 :
    Nat :=
  Nat.add ec85815_5526_1_1915 ec85815_5526_1_2025

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2102 :
    Nat :=
  Nat.add ec85815_5526_1_2006 ec85815_5526_1_2066

omit hf hc in
theorem ec85815_5526_1_2131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_922 (Nat.add ec85815_5526_1_728 ec85815_5526_1_1215) (Bool.or Bool.true Bool.true) :=
  ec85815_5526_1_934 ec85815_5526_1_728 ec85815_5526_1_1215 Bool.true Bool.true (ec85815_5526_1_944 ec85815_5526_1_700 Bool.true (nat_lit 38399) (ec85815_5526_1_936 ec85815_5526_1_197 ec85815_5526_1_140 ec85815_5526_1_450 ec85815_5526_1_484 (ec85815_5526_1_1156 (nat_lit 69) ec85815_5526_1_1773) (ec85815_5526_1_939 ec85815_5526_1_71 ec85815_5526_1_463 (nat_lit 100) (ec85815_5526_1_932 ec85815_5526_1_185 ec85815_5526_1_71 ec85815_5526_1_641 ec85815_5526_1_925)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec85815_5526_1_158 ec85815_5526_1_854 (Nat.add ec85815_5526_1_568 ec85815_5526_1_604) ec85815_5526_1_197 ec85815_5526_1_140 (Nat.mul (nat_lit 69) ec85815_5526_1_242) (Nat.mul (nat_lit 100) ec85815_5526_1_422) (ec85815_5526_1_988 ec85815_5526_1_134 ec85815_5526_1_242 (nat_lit 69) (ec85815_5526_1_958 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec85815_5526_1_1721)) (ec85815_5526_1_996 ec85815_5526_1_71 ec85815_5526_1_422 (nat_lit 100) (ec85815_5526_1_968 ec85815_5526_1_111 ec85815_5526_1_71 ec85815_5526_1_717 ec85815_5526_1_967)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5526_1_975 ec85815_5526_1_568 ec85815_5526_1_604 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5526_1_975 ec85815_5526_1_197 ec85815_5526_1_544 ec85815_5526_1_325 ec85815_5526_1_421 (ec85815_5526_1_996 ec85815_5526_1_134 ec85815_5526_1_275 (nat_lit 69) (ec85815_5526_1_968 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec85815_5526_1_1721)) (ec85815_5526_1_988 ec85815_5526_1_519 ec85815_5526_1_333 (nat_lit 100) (ec85815_5526_1_958 ec85815_5526_1_19 ec85815_5526_1_519 ec85815_5526_1_316 ec85815_5526_1_1542)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5526_1_975 ec85815_5526_1_570 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_5526_1_975 ec85815_5526_1_519 ec85815_5526_1_71 ec85815_5526_1_335 ec85815_5526_1_410 (ec85815_5526_1_968 ec85815_5526_1_19 ec85815_5526_1_519 ec85815_5526_1_316 ec85815_5526_1_1542) (ec85815_5526_1_958 ec85815_5526_1_111 ec85815_5526_1_71 ec85815_5526_1_717 ec85815_5526_1_967) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec85815_5526_1_934 ec85815_5526_1_657 ec85815_5526_1_878 Bool.true Bool.false (ec85815_5526_1_944 ec85815_5526_1_624 Bool.true (nat_lit 99) (ec85815_5526_1_936 ec85815_5526_1_218 ec85815_5526_1_150 ec85815_5526_1_455 ec85815_5526_1_384 (ec85815_5526_1_1156 (nat_lit 61479) ec85815_5526_1_1773) (ec85815_5526_1_939 ec85815_5526_1_70 ec85815_5526_1_306 (nat_lit 6400) (ec85815_5526_1_932 (nat_lit 1) ec85815_5526_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec85815_5526_1_1772)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 850232) ec85815_5526_1_184 ec85815_5526_1_648 (Nat.add ec85815_5526_1_662 ec85815_5526_1_605) ec85815_5526_1_218 ec85815_5526_1_150 (Nat.mul (nat_lit 61479) ec85815_5526_1_337) (Nat.mul (nat_lit 6400) ec85815_5526_1_231) (ec85815_5526_1_765 ec85815_5526_1_134 ec85815_5526_1_337 (nat_lit 61479) (ec85815_5526_1_746 ec85815_5526_1_44 ec85815_5526_1_134 ec85815_5526_1_281 ec85815_5526_1_1368)) (ec85815_5526_1_770 ec85815_5526_1_70 ec85815_5526_1_231 (nat_lit 6400) (ec85815_5526_1_749 (nat_lit 1) ec85815_5526_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec85815_5526_1_1559)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5526_1_754 ec85815_5526_1_662 ec85815_5526_1_605 Bool.true Bool.false (ec85815_5526_1_767 ec85815_5526_1_612 Bool.true (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5526_1_754 ec85815_5526_1_190 ec85815_5526_1_142 ec85815_5526_1_397 ec85815_5526_1_456 (ec85815_5526_1_770 ec85815_5526_1_134 ec85815_5526_1_338 (nat_lit 20493) (ec85815_5526_1_749 ec85815_5526_1_44 ec85815_5526_1_134 ec85815_5526_1_281 ec85815_5526_1_1368)) (ec85815_5526_1_765 ec85815_5526_1_66 ec85815_5526_1_423 (nat_lit 12800) (ec85815_5526_1_746 ec85815_5526_1_90 ec85815_5526_1_66 ec85815_5526_1_513 ec85815_5526_1_751)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec85815_5526_1_186 ec85815_5526_1_853 (Nat.add ec85815_5526_1_630 ec85815_5526_1_667) ec85815_5526_1_190 ec85815_5526_1_142 (Nat.mul (nat_lit 20493) ec85815_5526_1_286) (Nat.mul (nat_lit 12800) ec85815_5526_1_341) (ec85815_5526_1_999 ec85815_5526_1_134 ec85815_5526_1_286 (nat_lit 20493) (ec85815_5526_1_971 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec85815_5526_1_1700)) (ec85815_5526_1_994 ec85815_5526_1_66 ec85815_5526_1_341 (nat_lit 12800) (ec85815_5526_1_972 ec85815_5526_1_22 ec85815_5526_1_66 ec85815_5526_1_356 ec85815_5526_1_1545)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5526_1_956 ec85815_5526_1_630 ec85815_5526_1_667 Bool.true Bool.false (ec85815_5526_1_990 ec85815_5526_1_599 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5526_1_956 ec85815_5526_1_197 ec85815_5526_1_544 ec85815_5526_1_359 ec85815_5526_1_449 (ec85815_5526_1_994 ec85815_5526_1_134 ec85815_5526_1_237 (nat_lit 69) (ec85815_5526_1_972 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec85815_5526_1_1700)) (ec85815_5526_1_999 ec85815_5526_1_519 ec85815_5526_1_382 (nat_lit 100) (ec85815_5526_1_971 ec85815_5526_1_83 ec85815_5526_1_519 ec85815_5526_1_510 ec85815_5526_1_959)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec85815_5526_1_990 ec85815_5526_1_618 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec85815_5526_1_956 ec85815_5526_1_546 ec85815_5526_1_125 ec85815_5526_1_446 ec85815_5526_1_389 (ec85815_5526_1_994 ec85815_5526_1_519 ec85815_5526_1_405 (nat_lit 594) (ec85815_5526_1_972 ec85815_5526_1_83 ec85815_5526_1_519 ec85815_5526_1_510 ec85815_5526_1_959)) (ec85815_5526_1_999 ec85815_5526_1_66 ec85815_5526_1_358 (nat_lit 256) (ec85815_5526_1_971 ec85815_5526_1_22 ec85815_5526_1_66 ec85815_5526_1_356 ec85815_5526_1_1545)) ec85815_5526_1_381)))))) (ec85815_5526_1_767 ec85815_5526_1_573 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_5526_1_754 ec85815_5526_1_132 ec85815_5526_1_70 ec85815_5526_1_438 ec85815_5526_1_261 (ec85815_5526_1_770 ec85815_5526_1_66 ec85815_5526_1_403 (nat_lit 6) (ec85815_5526_1_749 ec85815_5526_1_90 ec85815_5526_1_66 ec85815_5526_1_513 ec85815_5526_1_751)) (ec85815_5526_1_746 (nat_lit 1) ec85815_5526_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232)) ec85815_5526_1_1559) ec85815_5526_1_199)))))) (ec85815_5526_1_944 ec85815_5526_1_846 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_5526_1_922 ec85815_5526_1_361 ec85815_5526_1_65 ec85815_5526_1_652 ec85815_5526_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec85815_5526_1_922 ec85815_5526_1_144 ec85815_5526_1_70 ec85815_5526_1_486 ec85815_5526_1_363 (ec85815_5526_1_938 ec85815_5526_1_71 ec85815_5526_1_473 (nat_lit 6) (ec85815_5526_1_931 ec85815_5526_1_185 ec85815_5526_1_71 ec85815_5526_1_641 ec85815_5526_1_925)) (ec85815_5526_1_931 (nat_lit 1) ec85815_5526_1_70 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000)) ec85815_5526_1_1772)) (ec85815_5526_1_932 ec85815_5526_1_95 ec85815_5526_1_65 ec85815_5526_1_508 ec85815_5526_1_1525) ec85815_5526_1_370)))

omit hf hc in
theorem ec85815_5526_1_2144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) (Nat.add ec85815_5526_1_690 ec85815_5526_1_880) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1257 P ec85815_5526_1_690 ec85815_5526_1_880 Bool.true Bool.false (ec85815_5526_1_1265 P ec85815_5526_1_634 Bool.true (nat_lit 63) (ec85815_5526_1_1261 P ec85815_5526_1_260 ec85815_5526_1_135 ec85815_5526_1_418 ec85815_5526_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5526_1_1247 P) ec85815_5526_1_208 ec85815_5526_1_418 (ec85815_5526_1_1349 P (nat_lit 833) (ec85815_5526_1_1890 P))) (ec85815_5526_1_1259 P ec85815_5526_1_79 ec85815_5526_1_437 (nat_lit 512) (ec85815_5526_1_1248 P ec85815_5526_1_85 ec85815_5526_1_79 (ec85815_5526_1_894 P) (ec85815_5526_1_1723 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7428) ec85815_5526_1_181 ec85815_5526_1_645 (Nat.add ec85815_5526_1_566 ec85815_5526_1_601) ec85815_5526_1_260 ec85815_5526_1_135 (Nat.mul (nat_lit 833) ec85815_5526_1_245) (Nat.mul (nat_lit 512) ec85815_5526_1_415) (ec85815_5526_1_771 ec85815_5526_1_134 ec85815_5526_1_245 (nat_lit 833) (ec85815_5526_1_747 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7428)) ec85815_5526_1_1560)) (ec85815_5526_1_771 ec85815_5526_1_79 ec85815_5526_1_415 (nat_lit 512) (ec85815_5526_1_747 ec85815_5526_1_105 ec85815_5526_1_79 ec85815_5526_1_514 ec85815_5526_1_755)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5526_1_745 ec85815_5526_1_566 ec85815_5526_1_601 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5526_1_745 ec85815_5526_1_126 ec85815_5526_1_208 ec85815_5526_1_425 ec85815_5526_1_350 (ec85815_5526_1_771 ec85815_5526_1_66 ec85815_5526_1_352 (nat_lit 512) (ec85815_5526_1_747 ec85815_5526_1_32 ec85815_5526_1_66 ec85815_5526_1_303 ec85815_5526_1_1370)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec85815_5526_1_745 ec85815_5526_1_134 ec85815_5526_1_278 (nat_lit 833) (ec85815_5526_1_748 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7428)) ec85815_5526_1_1560)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 50700) ec85815_5526_1_155 ec85815_5526_1_850 (Nat.add ec85815_5526_1_632 ec85815_5526_1_666) ec85815_5526_1_126 ec85815_5526_1_208 (Nat.mul (nat_lit 512) ec85815_5526_1_320) (Nat.mul (nat_lit 833) ec85815_5526_1_255) (ec85815_5526_1_995 ec85815_5526_1_66 ec85815_5526_1_320 (nat_lit 512) (ec85815_5526_1_962 ec85815_5526_1_39 ec85815_5526_1_66 ec85815_5526_1_323 ec85815_5526_1_1544)) (ec85815_5526_1_987 ec85815_5526_1_134 ec85815_5526_1_255 (nat_lit 833) (ec85815_5526_1_951 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec85815_5526_1_1699)) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5526_1_964 ec85815_5526_1_632 ec85815_5526_1_666 Bool.true Bool.false (ec85815_5526_1_984 ec85815_5526_1_590 Bool.true (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5526_1_964 ec85815_5526_1_542 ec85815_5526_1_195 ec85815_5526_1_440 ec85815_5526_1_307 (ec85815_5526_1_987 ec85815_5526_1_519 ec85815_5526_1_394 (nat_lit 10) (ec85815_5526_1_951 ec85815_5526_1_96 ec85815_5526_1_519 ec85815_5526_1_516 ec85815_5526_1_953)) (ec85815_5526_1_995 ec85815_5526_1_134 ec85815_5526_1_244 (nat_lit 7) (ec85815_5526_1_962 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 50700)) ec85815_5526_1_1699)) ec85815_5526_1_2000)) (ec85815_5526_1_984 ec85815_5526_1_621 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec85815_5526_1_964 ec85815_5526_1_125 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec85815_5526_1_519) ec85815_5526_1_387 ec85815_5526_1_447 (ec85815_5526_1_987 ec85815_5526_1_66 ec85815_5526_1_360 (nat_lit 256) (ec85815_5526_1_951 ec85815_5526_1_39 ec85815_5526_1_66 ec85815_5526_1_323 ec85815_5526_1_1544)) (ec85815_5526_1_995 ec85815_5526_1_519 ec85815_5526_1_396 (nat_lit 595) (ec85815_5526_1_962 ec85815_5526_1_96 ec85815_5526_1_519 ec85815_5526_1_516 ec85815_5526_1_953)) ec85815_5526_1_374.2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5526_1_745 ec85815_5526_1_580 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_5526_1_745 ec85815_5526_1_113 ec85815_5526_1_79 ec85815_5526_1_347 ec85815_5526_1_388 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec85815_5526_1_745 ec85815_5526_1_66 ec85815_5526_1_347 (ec85815_5526_1_748 ec85815_5526_1_32 ec85815_5526_1_66 ec85815_5526_1_303 ec85815_5526_1_1370)) (ec85815_5526_1_748 ec85815_5526_1_105 ec85815_5526_1_79 ec85815_5526_1_514 ec85815_5526_1_755) ec85815_5526_1_21)))))) (ec85815_5526_1_1265 P ec85815_5526_1_842 Bool.false (nat_lit 32767) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5526_1_1247 P) (ec85815_5526_1_372 P) (ec85815_5526_1_708 P) ec85815_5526_1_670 ec85815_5526_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec85815_5526_1_1247 P) (ec85815_5526_1_167 P) ec85815_5526_1_79 ec85815_5526_1_470 ec85815_5526_1_453 (ec85815_5526_1_1250 P ec85815_5526_1_163 (ec85815_5526_1_167 P) (ec85815_5526_1_1060 P) (ec85815_5526_1_1251 P)) (ec85815_5526_1_1250 P ec85815_5526_1_85 ec85815_5526_1_79 (ec85815_5526_1_894 P) (ec85815_5526_1_1723 P))) (ec85815_5526_1_1248 P ec85815_5526_1_16 (ec85815_5526_1_708 P) ec85815_5526_1_313 (ec85815_5526_1_1823 P)) (ec85815_5526_1_2079 P)))

omit hf hc in
theorem ec85815_5526_1_2145 :
    @LT.lt.{0} Real Real.instLT ec85815_5526_1_206 ec85815_5526_1_147 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55670000) ec85815_5526_1_288 ec85815_5526_1_812 (Nat.add ec85815_5526_1_728 ec85815_5526_1_1215) ec85815_5526_1_206 ec85815_5526_1_147 (Nat.mul (nat_lit 3519) ec85815_5526_1_409) (Nat.mul (nat_lit 256) ec85815_5526_1_434) (ec85815_5526_1_939 ec85815_5526_1_134 ec85815_5526_1_409 (nat_lit 3519) (ec85815_5526_1_932 ec85815_5526_1_23 ec85815_5526_1_134 ec85815_5526_1_248 ec85815_5526_1_1702)) (ec85815_5526_1_938 ec85815_5526_1_65 ec85815_5526_1_434 (nat_lit 256) (ec85815_5526_1_931 ec85815_5526_1_95 ec85815_5526_1_65 ec85815_5526_1_508 ec85815_5526_1_1525)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) ec85815_5526_1_2131

omit hf hc in
theorem ec85815_5526_1_2156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_1057 (Nat.add ec85815_5526_1_314 ec85815_5526_1_436) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec85815_5526_1_1057 ec85815_5526_1_206 ec85815_5526_1_147 ec85815_5526_1_314 ec85815_5526_1_436 (ec85815_5526_1_1077 ec85815_5526_1_134 ec85815_5526_1_239 (nat_lit 3519) (ec85815_5526_1_1051 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec85815_5526_1_1752)) (ec85815_5526_1_1073 ec85815_5526_1_65 ec85815_5526_1_383 (nat_lit 256) (ec85815_5526_1_1063 ec85815_5526_1_93 ec85815_5526_1_65 ec85815_5526_1_782 ec85815_5526_1_1054)) ec85815_5526_1_2145

omit hf hc in
theorem ec85815_5526_1_2157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_1057 ec85815_5526_1_607 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_1057 (Nat.add ec85815_5526_1_593 ec85815_5526_1_607) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec85815_5526_1_1057 ec85815_5526_1_593 ec85815_5526_1_607 Bool.true Bool.false ec85815_5526_1_2156

omit hf hc in
theorem ec85815_5526_1_2173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec85815_5526_1_1057 (Nat.add ec85815_5526_1_593 ec85815_5526_1_607) (Bool.or Bool.true Bool.false) :=
  ec85815_5526_1_2157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec85815_5526_1_1057 ec85815_5526_1_572 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec85815_5526_1_1057 ec85815_5526_1_65 ec85815_5526_1_594 ec85815_5526_1_402 ec85815_5526_1_365 (ec85815_5526_1_1051 ec85815_5526_1_93 ec85815_5526_1_65 ec85815_5526_1_782 ec85815_5526_1_1054) (ec85815_5526_1_1063 ec85815_5526_1_48 ec85815_5526_1_594 ec85815_5526_1_357 ec85815_5526_1_1591) ec85815_5526_1_911))

omit hf hc in
theorem ec85815_5526_1_2187 :
    @LT.lt.{0} Real Real.instLT ec85815_5526_1_206 ec85815_5526_1_615 :=
  ec85815_5526_1_247 ec85815_5526_1_916 (Nat.add ec85815_5526_1_593 ec85815_5526_1_607) ec85815_5526_1_206 ec85815_5526_1_615 ec85815_5526_1_349 (Nat.mul (nat_lit 256) ec85815_5526_1_355) (ec85815_5526_1_1073 ec85815_5526_1_134 ec85815_5526_1_287 (nat_lit 3519) (ec85815_5526_1_1063 (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) ec85815_5526_1_1752)) (ec85815_5526_1_1077 ec85815_5526_1_594 ec85815_5526_1_355 (nat_lit 256) (ec85815_5526_1_1051 ec85815_5526_1_48 ec85815_5526_1_594 ec85815_5526_1_357 ec85815_5526_1_1591)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec85815_5526_1_2173

omit hf hc in
theorem ec85815_5526_1_2206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1093 P) (Nat.add ec85815_5526_1_314 ec85815_5526_1_414) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_1093 P) ec85815_5526_1_206 ec85815_5526_1_615 ec85815_5526_1_314 ec85815_5526_1_414 (ec85815_5526_1_1102 P ec85815_5526_1_134 ec85815_5526_1_239 (nat_lit 3519) (ec85815_5526_1_1099 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec85815_5526_1_1758 P))) (ec85815_5526_1_1110 P ec85815_5526_1_594 ec85815_5526_1_365 (nat_lit 256) (ec85815_5526_1_1096 P ec85815_5526_1_48 ec85815_5526_1_594 ec85815_5526_1_357 (ec85815_5526_1_1606 P))) ec85815_5526_1_2187

omit hf hc in
theorem ec85815_5526_1_2210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1093 P) ec85815_5526_1_609 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1093 P) (Nat.add ec85815_5526_1_578 ec85815_5526_1_609) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_1093 P) ec85815_5526_1_578 ec85815_5526_1_609 Bool.true Bool.false (ec85815_5526_1_2206 P)

omit hf hc in
theorem ec85815_5526_1_2241 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1093 P) (Nat.add ec85815_5526_1_578 ec85815_5526_1_609) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2210 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_1093 P) ec85815_5526_1_579 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_1093 P) ec85815_5526_1_594 (ec85815_5526_1_152 P) ec85815_5526_1_355 ec85815_5526_1_383 (ec85815_5526_1_1099 P ec85815_5526_1_48 ec85815_5526_1_594 ec85815_5526_1_357 (ec85815_5526_1_1606 P)) (ec85815_5526_1_1096 P ec85815_5526_1_93 (ec85815_5526_1_152 P) ec85815_5526_1_782 (ec85815_5526_1_1098 P)) (ec85815_5526_1_2022 P)))

omit hf hc in
theorem ec85815_5526_1_2263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_5526_1_206 (ec85815_5526_1_276 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_247 (ec85815_5526_1_961 P) ec85815_5526_1_915 ec85815_5526_1_206 (ec85815_5526_1_276 P) ec85815_5526_1_349 ec85815_5526_1_435 (ec85815_5526_1_1110 P ec85815_5526_1_134 ec85815_5526_1_287 (nat_lit 3519) (ec85815_5526_1_1096 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec85815_5526_1_1758 P))) (ec85815_5526_1_1102 P (ec85815_5526_1_152 P) ec85815_5526_1_402 (nat_lit 256) (ec85815_5526_1_1099 P ec85815_5526_1_93 (ec85815_5526_1_152 P) ec85815_5526_1_782 (ec85815_5526_1_1098 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_5526_1_2241 P)

omit hf hc in
theorem ec85815_5526_1_2277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_807 P) (Nat.add ec85815_5526_1_314 ec85815_5526_1_414) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_807 P) ec85815_5526_1_206 (ec85815_5526_1_276 P) ec85815_5526_1_314 ec85815_5526_1_414 (ec85815_5526_1_820 P ec85815_5526_1_134 ec85815_5526_1_239 (nat_lit 3519) (ec85815_5526_1_802 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec85815_5526_1_1605 P))) (ec85815_5526_1_819 P (ec85815_5526_1_152 P) ec85815_5526_1_365 (nat_lit 256) (ec85815_5526_1_801 P ec85815_5526_1_48 (ec85815_5526_1_152 P) ec85815_5526_1_357 (ec85815_5526_1_1425 P))) (ec85815_5526_1_2263 P)

omit hf hc in
theorem ec85815_5526_1_2278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_807 P) ec85815_5526_1_609 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_807 P) (Nat.add ec85815_5526_1_578 ec85815_5526_1_609) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_807 P) ec85815_5526_1_578 ec85815_5526_1_609 Bool.true Bool.false (ec85815_5526_1_2277 P)

omit hf hc in
theorem ec85815_5526_1_2323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_807 P) (Nat.add ec85815_5526_1_578 ec85815_5526_1_609) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2278 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_807 P) ec85815_5526_1_579 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_807 P) (ec85815_5526_1_152 P) (ec85815_5526_1_103 P) ec85815_5526_1_355 ec85815_5526_1_383 (ec85815_5526_1_802 P ec85815_5526_1_48 (ec85815_5526_1_152 P) ec85815_5526_1_357 (ec85815_5526_1_1425 P)) (ec85815_5526_1_801 P ec85815_5526_1_93 (ec85815_5526_1_103 P) (ec85815_5526_1_539 P) (ec85815_5526_1_813 P)) (ec85815_5526_1_2024 P)))

omit hf hc in
theorem ec85815_5526_1_2333 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_5526_1_206 (ec85815_5526_1_175 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_247 (ec85815_5526_1_697 P) ec85815_5526_1_915 ec85815_5526_1_206 (ec85815_5526_1_175 P) ec85815_5526_1_349 ec85815_5526_1_435 (ec85815_5526_1_819 P ec85815_5526_1_134 ec85815_5526_1_287 (nat_lit 3519) (ec85815_5526_1_801 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec85815_5526_1_1605 P))) (ec85815_5526_1_820 P (ec85815_5526_1_103 P) ec85815_5526_1_402 (nat_lit 256) (ec85815_5526_1_802 P ec85815_5526_1_93 (ec85815_5526_1_103 P) (ec85815_5526_1_539 P) (ec85815_5526_1_813 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_5526_1_2323 P)

omit hf hc in
theorem ec85815_5526_1_2355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1020 P) (Nat.add ec85815_5526_1_309 ec85815_5526_1_452) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_1020 P) ec85815_5526_1_206 (ec85815_5526_1_175 P) ec85815_5526_1_309 ec85815_5526_1_452 (ec85815_5526_1_1024 P ec85815_5526_1_134 ec85815_5526_1_243 (nat_lit 3519) (ec85815_5526_1_1001 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec85815_5526_1_1729 P))) (ec85815_5526_1_1026 P (ec85815_5526_1_103 P) ec85815_5526_1_419 (nat_lit 256) (ec85815_5526_1_1007 P ec85815_5526_1_80 (ec85815_5526_1_103 P) (ec85815_5526_1_730 P) (ec85815_5526_1_1008 P))) (ec85815_5526_1_2333 P)

omit hf hc in
theorem ec85815_5526_1_2359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1020 P) (Nat.mul (Nat.succ (nat_lit 299)) ec85815_5526_1_588) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1025 P ec85815_5526_1_588 Bool.true (nat_lit 299) (ec85815_5526_1_2355 P)

omit hf hc in
theorem ec85815_5526_1_2363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1020 P) ec85815_5526_1_631 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1020 P) (Nat.add ec85815_5526_1_629 ec85815_5526_1_631) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_1020 P) ec85815_5526_1_629 ec85815_5526_1_631 Bool.true Bool.false (ec85815_5526_1_2359 P)

omit hf hc in
theorem ec85815_5526_1_2384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1020 P) (Nat.add ec85815_5526_1_629 ec85815_5526_1_631) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2363 P (ec85815_5526_1_1025 P ec85815_5526_1_595 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5526_1_1020 P) (ec85815_5526_1_166 P) (ec85815_5526_1_529 P) ec85815_5526_1_439 ec85815_5526_1_354 (ec85815_5526_1_1024 P (ec85815_5526_1_103 P) ec85815_5526_1_399 (nat_lit 300) (ec85815_5526_1_1001 P ec85815_5526_1_80 (ec85815_5526_1_103 P) (ec85815_5526_1_730 P) (ec85815_5526_1_1008 P))) (ec85815_5526_1_1007 P ec85815_5526_1_56 (ec85815_5526_1_529 P) ec85815_5526_1_348 (ec85815_5526_1_1557 P)) (ec85815_5526_1_431 P)))

omit hf hc in
theorem ec85815_5526_1_2407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_5526_1_222 (ec85815_5526_1_562 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec85815_5526_1_168 (ec85815_5526_1_876 P) (Nat.add ec85815_5526_1_629 ec85815_5526_1_631) ec85815_5526_1_222 (ec85815_5526_1_562 P) (Nat.mul (nat_lit 263925) ec85815_5526_1_265) (Nat.mul (nat_lit 64) ec85815_5526_1_304) (ec85815_5526_1_1026 P ec85815_5526_1_134 ec85815_5526_1_265 (nat_lit 263925) (ec85815_5526_1_1007 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec85815_5526_1_1729 P))) (ec85815_5526_1_1024 P (ec85815_5526_1_529 P) ec85815_5526_1_304 (nat_lit 64) (ec85815_5526_1_1001 P ec85815_5526_1_56 (ec85815_5526_1_529 P) ec85815_5526_1_348 (ec85815_5526_1_1557 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec85815_5526_1_2384 P)

omit hf hc in
theorem ec85815_5526_1_2433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_989 P) (Nat.add ec85815_5526_1_315 ec85815_5526_1_406) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_989 P) ec85815_5526_1_222 (ec85815_5526_1_562 P) ec85815_5526_1_315 ec85815_5526_1_406 (ec85815_5526_1_1005 P ec85815_5526_1_134 ec85815_5526_1_249 (nat_lit 263925) (ec85815_5526_1_1000 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec85815_5526_1_1724 P))) (ec85815_5526_1_1012 P (ec85815_5526_1_529 P) ec85815_5526_1_343 (nat_lit 64) (ec85815_5526_1_992 P ec85815_5526_1_45 (ec85815_5526_1_529 P) ec85815_5526_1_340 (ec85815_5526_1_1548 P))) (ec85815_5526_1_2407 P)

omit hf hc in
theorem ec85815_5526_1_2435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_989 P) ec85815_5526_1_602 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_989 P) (Nat.add ec85815_5526_1_574 ec85815_5526_1_602) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_989 P) ec85815_5526_1_574 ec85815_5526_1_602 Bool.true Bool.false (ec85815_5526_1_2433 P)

omit hf hc in
theorem ec85815_5526_1_2474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_989 P) (Nat.add ec85815_5526_1_574 ec85815_5526_1_602) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2435 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_989 P) ec85815_5526_1_582 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_989 P) (ec85815_5526_1_529 P) (ec85815_5526_1_72 P) ec85815_5526_1_326 ec85815_5526_1_424 (ec85815_5526_1_1000 P ec85815_5526_1_45 (ec85815_5526_1_529 P) ec85815_5526_1_340 (ec85815_5526_1_1548 P)) (ec85815_5526_1_992 P ec85815_5526_1_104 (ec85815_5526_1_72 P) (ec85815_5526_1_731 P) (ec85815_5526_1_985 P)) (ec85815_5526_1_2043 P)))

omit hf hc in
theorem ec85815_5526_1_2487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_5526_1_222 (ec85815_5526_1_149 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_269 (ec85815_5526_1_865 P) (Nat.add ec85815_5526_1_574 ec85815_5526_1_602) ec85815_5526_1_222 (ec85815_5526_1_149 P) ec85815_5526_1_330 (Nat.mul (nat_lit 64) ec85815_5526_1_385) (ec85815_5526_1_1012 P ec85815_5526_1_134 ec85815_5526_1_229 (nat_lit 263925) (ec85815_5526_1_992 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec85815_5526_1_1724 P))) (ec85815_5526_1_1005 P (ec85815_5526_1_72 P) ec85815_5526_1_385 (nat_lit 64) (ec85815_5526_1_1000 P ec85815_5526_1_104 (ec85815_5526_1_72 P) (ec85815_5526_1_731 P) (ec85815_5526_1_985 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_5526_1_2474 P)

omit hf hc in
theorem ec85815_5526_1_2496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_792 P) (Nat.add ec85815_5526_1_315 ec85815_5526_1_454) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec85815_5526_1_792 P) ec85815_5526_1_222 (ec85815_5526_1_149 P) ec85815_5526_1_315 ec85815_5526_1_454 (ec85815_5526_1_810 P ec85815_5526_1_134 ec85815_5526_1_249 (nat_lit 263925) (ec85815_5526_1_787 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec85815_5526_1_1600 P))) (ec85815_5526_1_805 P (ec85815_5526_1_72 P) ec85815_5526_1_424 (nat_lit 64) (ec85815_5526_1_798 P ec85815_5526_1_104 (ec85815_5526_1_72 P) (ec85815_5526_1_551 P) (ec85815_5526_1_785 P))) (ec85815_5526_1_2487 P)

omit hf hc in
theorem ec85815_5526_1_2498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_792 P) ec85815_5526_1_610 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_792 P) (Nat.add ec85815_5526_1_592 ec85815_5526_1_610) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_792 P) ec85815_5526_1_592 ec85815_5526_1_610 Bool.true Bool.false (ec85815_5526_1_2496 P)

omit hf hc in
theorem ec85815_5526_1_2510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_792 P) (Nat.add ec85815_5526_1_592 ec85815_5526_1_610) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2498 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec85815_5526_1_792 P) ec85815_5526_1_584 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec85815_5526_1_792 P) (ec85815_5526_1_72 P) (ec85815_5526_1_167 P) ec85815_5526_1_385 ec85815_5526_1_343 (ec85815_5526_1_787 P ec85815_5526_1_104 (ec85815_5526_1_72 P) (ec85815_5526_1_551 P) (ec85815_5526_1_785 P)) (ec85815_5526_1_798 P ec85815_5526_1_45 (ec85815_5526_1_167 P) ec85815_5526_1_340 (ec85815_5526_1_1414 P)) (ec85815_5526_1_73 P)))

omit hf hc in
theorem ec85815_5526_1_2522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_5526_1_222 (ec85815_5526_1_241 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_269 (ec85815_5526_1_682 P) (Nat.add ec85815_5526_1_592 ec85815_5526_1_610) ec85815_5526_1_222 (ec85815_5526_1_241 P) ec85815_5526_1_330 (Nat.mul (nat_lit 64) ec85815_5526_1_326) (ec85815_5526_1_805 P ec85815_5526_1_134 ec85815_5526_1_229 (nat_lit 263925) (ec85815_5526_1_798 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec85815_5526_1_1600 P))) (ec85815_5526_1_810 P (ec85815_5526_1_167 P) ec85815_5526_1_326 (nat_lit 64) (ec85815_5526_1_787 P ec85815_5526_1_45 (ec85815_5526_1_167 P) ec85815_5526_1_340 (ec85815_5526_1_1414 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec85815_5526_1_2510 P)

omit hf hc in
theorem ec85815_5526_1_2540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) (Nat.add ec85815_5526_1_413 ec85815_5526_1_490) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1261 P ec85815_5526_1_222 (ec85815_5526_1_241 P) ec85815_5526_1_413 ec85815_5526_1_490 (ec85815_5526_1_1255 P ec85815_5526_1_134 ec85815_5526_1_345 (nat_lit 263925) (ec85815_5526_1_1250 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 540911616)) (ec85815_5526_1_1868 P))) (ec85815_5526_1_1259 P (ec85815_5526_1_167 P) ec85815_5526_1_478 (nat_lit 64) (ec85815_5526_1_1248 P ec85815_5526_1_163 (ec85815_5526_1_167 P) (ec85815_5526_1_1060 P) (ec85815_5526_1_1251 P))) (ec85815_5526_1_2522 P)

omit hf hc in
theorem ec85815_5526_1_2545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) (Nat.mul (Nat.succ (nat_lit 511)) ec85815_5526_1_679) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1265 P ec85815_5526_1_679 Bool.true (nat_lit 511) (ec85815_5526_1_2540 P)

omit hf hc in
theorem ec85815_5526_1_2547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) ec85815_5526_1_1232 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) (Nat.add ec85815_5526_1_709 ec85815_5526_1_1232) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1257 P ec85815_5526_1_709 ec85815_5526_1_1232 Bool.true Bool.true (ec85815_5526_1_2545 P)

omit hf hc in
theorem ec85815_5526_1_2694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1247 P) (Nat.add ec85815_5526_1_709 ec85815_5526_1_1232) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2547 P (ec85815_5526_1_2144 P)

omit hf hc in
theorem ec85815_5526_1_2722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_5526_1_205 (ec85815_5526_1_727 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 540911616) ec85815_5526_1_283 (ec85815_5526_1_1196 P) (Nat.add ec85815_5526_1_709 ec85815_5526_1_1232) ec85815_5526_1_205 (ec85815_5526_1_727 P) (Nat.mul (nat_lit 2110567) ec85815_5526_1_364) (Nat.mul (nat_lit 512) ec85815_5526_1_426) (ec85815_5526_1_1349 P (nat_lit 2110567) (ec85815_5526_1_1890 P)) (ec85815_5526_1_1255 P (ec85815_5526_1_708 P) ec85815_5526_1_426 (nat_lit 512) (ec85815_5526_1_1250 P ec85815_5526_1_16 (ec85815_5526_1_708 P) ec85815_5526_1_313 (ec85815_5526_1_1823 P))) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec85815_5526_1_2694 P)

omit hf hc in
theorem ec85815_5526_1_2741 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1317 P) (Nat.add ec85815_5526_1_312 ec85815_5526_1_407) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1326 P ec85815_5526_1_205 (ec85815_5526_1_727 P) ec85815_5526_1_312 ec85815_5526_1_407 (ec85815_5526_1_1322 P ec85815_5526_1_134 ec85815_5526_1_267 (nat_lit 2110567) (ec85815_5526_1_1314 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 553406695424)) (ec85815_5526_1_1839 P))) (ec85815_5526_1_1328 P (ec85815_5526_1_708 P) ec85815_5526_1_327 (nat_lit 512) (ec85815_5526_1_1316 P ec85815_5526_1_0 (ec85815_5526_1_708 P) ec85815_5526_1_334 (ec85815_5526_1_1759 P))) (ec85815_5526_1_2722 P)

omit hf hc in
theorem ec85815_5526_1_2742 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) (Nat.add ec85815_5526_1_393 ec85815_5526_1_495) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1369 P ec85815_5526_1_205 (ec85815_5526_1_727 P) ec85815_5526_1_393 ec85815_5526_1_495 (ec85815_5526_1_1371 P ec85815_5526_1_134 ec85815_5526_1_336 (nat_lit 2110567) (ec85815_5526_1_1354 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 85774360)) (ec85815_5526_1_1881 P))) (ec85815_5526_1_1363 P (ec85815_5526_1_708 P) ec85815_5526_1_465 (nat_lit 512) (ec85815_5526_1_1353 P ec85815_5526_1_153 (ec85815_5526_1_708 P) ec85815_5526_1_896 (ec85815_5526_1_1356 P))) (ec85815_5526_1_2722 P)

omit hf hc in
theorem ec85815_5526_1_2743 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1317 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_585) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1329 P ec85815_5526_1_585 Bool.true (nat_lit 65535) (ec85815_5526_1_2741 P)

omit hf hc in
theorem ec85815_5526_1_2747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) (Nat.mul (Nat.succ (nat_lit 9)) ec85815_5526_1_678) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1377 P ec85815_5526_1_678 Bool.true (nat_lit 9) (ec85815_5526_1_2742 P)

omit hf hc in
theorem ec85815_5526_1_2749 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1317 P) ec85815_5526_1_776 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1317 P) (Nat.add ec85815_5526_1_608 ec85815_5526_1_776) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec85815_5526_1_1317 P) ec85815_5526_1_608 ec85815_5526_1_776 Bool.true Bool.true (ec85815_5526_1_2743 P)

omit hf hc in
theorem ec85815_5526_1_2750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) ec85815_5526_1_460 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) (Nat.add ec85815_5526_1_714 ec85815_5526_1_460) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1364 P ec85815_5526_1_714 ec85815_5526_1_460 Bool.true Bool.true (ec85815_5526_1_2747 P)

omit hf hc in
theorem ec85815_5526_1_2761 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) (Nat.add ec85815_5526_1_714 ec85815_5526_1_460) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2750 P (ec85815_5526_1_1377 P ec85815_5526_1_390 Bool.true (nat_lit 20876293) (ec85815_5526_1_1369 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_134 (nat_lit 0) ec85815_5526_1_351 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec85815_5526_1_1351 P)) (ec85815_5526_1_1904 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hf hc in
theorem ec85815_5526_1_2805 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1317 P) (Nat.add ec85815_5526_1_608 ec85815_5526_1_776) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2749 P (ec85815_5526_1_1329 P ec85815_5526_1_743 Bool.true (nat_lit 511) (ec85815_5526_1_1326 P (ec85815_5526_1_729 P) (ec85815_5526_1_811 P) ec85815_5526_1_427 ec85815_5526_1_586 (ec85815_5526_1_1322 P (ec85815_5526_1_708 P) ec85815_5526_1_332 (nat_lit 65536) (ec85815_5526_1_1314 P ec85815_5526_1_0 (ec85815_5526_1_708 P) ec85815_5526_1_334 (ec85815_5526_1_1759 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5526_1_1317 P) (ec85815_5526_1_701 P) ec85815_5526_1_220 ec85815_5526_1_398 ec85815_5526_1_302 (ec85815_5526_1_1314 P ec85815_5526_1_120 (ec85815_5526_1_684 P) (ec85815_5526_1_897 P) (ec85815_5526_1_1318 P)) (ec85815_5526_1_1413 P (nat_lit 1048576) (ec85815_5526_1_1872 P))) (ec85815_5526_1_2080 P)))

omit hf hc in
theorem ec85815_5526_1_2816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1351 P) (Nat.add ec85815_5526_1_908 ec85815_5526_1_912) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1364 P ec85815_5526_1_908 ec85815_5526_1_912 Bool.true Bool.true (ec85815_5526_1_1364 P ec85815_5526_1_480 ec85815_5526_1_692 Bool.false Bool.true (ec85815_5526_1_1377 P ec85815_5526_1_433 Bool.false (nat_lit 5119) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec85815_5526_1_1351 P) ec85815_5526_1_204 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_412 (nat_lit 0) (ec85815_5526_1_1354 P ec85815_5526_1_52 ec85815_5526_1_204 ec85815_5526_1_346 (ec85815_5526_1_1845 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec85815_5526_1_1351 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec85815_5526_1_204 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec85815_5526_1_1377 P ec85815_5526_1_640 Bool.true (nat_lit 32767) (ec85815_5526_1_1369 P ec85815_5526_1_542 ec85815_5526_1_195 ec85815_5526_1_464 ec85815_5526_1_420 (ec85815_5526_1_1371 P ec85815_5526_1_519 ec85815_5526_1_451 (nat_lit 10) (ec85815_5526_1_1354 P ec85815_5526_1_89 ec85815_5526_1_519 ec85815_5526_1_554 (ec85815_5526_1_1776 P))) (ec85815_5526_1_1363 P ec85815_5526_1_134 ec85815_5526_1_351 (nat_lit 7) (ec85815_5526_1_1904 P)) ec85815_5526_1_2000))) (ec85815_5526_1_2761 P)

omit hf hc in
theorem ec85815_5526_1_2818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_684 P) ec85815_5526_1_280 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 553406695424) ec85815_5526_1_177 (ec85815_5526_1_1268 P) (Nat.add ec85815_5526_1_608 ec85815_5526_1_776) (ec85815_5526_1_684 P) ec85815_5526_1_280 (ec85815_5526_1_226 ec85815_5526_1_120) ec85815_5526_1_310 (ec85815_5526_1_1316 P ec85815_5526_1_120 (ec85815_5526_1_684 P) (ec85815_5526_1_897 P) (ec85815_5526_1_1318 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5526_1_1317 P) ec85815_5526_1_224 ec85815_5526_1_310 (ec85815_5526_1_1413 P (nat_lit 269104000) (ec85815_5526_1_1872 P))) (nat_lit 511) (@Eq.refl.{1} Bool Bool.true) (ec85815_5526_1_2805 P)

omit hf hc in
theorem ec85815_5526_1_2836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_974 P) (Nat.add ec85815_5526_1_234 ec85815_5526_1_251) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_993 P (ec85815_5526_1_684 P) ec85815_5526_1_280 ec85815_5526_1_234 ec85815_5526_1_251 (ec85815_5526_1_973 P ec85815_5526_1_24 (ec85815_5526_1_684 P) ec85815_5526_1_305 (ec85815_5526_1_982 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec85815_5526_1_974 P) ec85815_5526_1_134 ec85815_5526_1_173 (nat_lit 269104000) (ec85815_5526_1_973 P (nat_lit 1) ec85815_5526_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076416004)) (ec85815_5526_1_1546 P))) (ec85815_5526_1_2818 P)

omit hf hc in
theorem ec85815_5526_1_2853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec85815_5526_1_661 (ec85815_5526_1_708 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 85774360) ec85815_5526_1_257 (ec85815_5526_1_1288 P) (Nat.add ec85815_5526_1_908 ec85815_5526_1_912) ec85815_5526_1_661 (ec85815_5526_1_708 P) (Nat.add ec85815_5526_1_417 ec85815_5526_1_461) (ec85815_5526_1_300 ec85815_5526_1_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec85815_5526_1_1351 P) ec85815_5526_1_204 ec85815_5526_1_543 ec85815_5526_1_417 ec85815_5526_1_461 (ec85815_5526_1_1353 P ec85815_5526_1_52 ec85815_5526_1_204 ec85815_5526_1_346 (ec85815_5526_1_1845 P)) (ec85815_5526_1_1363 P ec85815_5526_1_519 ec85815_5526_1_445 (nat_lit 64) (ec85815_5526_1_1353 P ec85815_5526_1_89 ec85815_5526_1_519 ec85815_5526_1_554 (ec85815_5526_1_1776 P)))) (ec85815_5526_1_1354 P ec85815_5526_1_153 (ec85815_5526_1_708 P) ec85815_5526_1_896 (ec85815_5526_1_1356 P)) (nat_lit 5119) (@Eq.refl.{1} Bool Bool.true) (ec85815_5526_1_2816 P)

omit hf hc in
theorem ec85815_5526_1_3456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1980 P C f i) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_1984 P C f i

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
theorem ec27420_3653_1_390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_181 ec27420_3653_1_196) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_343 P (ec27420_3653_1_384 P)

omit hy in
theorem ec27420_3653_1_391 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) ec27420_3653_1_213 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27420_3653_1_230 P) (Nat.add ec27420_3653_1_211 ec27420_3653_1_213) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec27420_3653_1_238 P ec27420_3653_1_211 ec27420_3653_1_213 Bool.false Bool.false (ec27420_3653_1_390 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


