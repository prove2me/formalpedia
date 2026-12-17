-- Prove2me | Definitions.hex_0b.hex_07.Def_OAIQ844VE536
-- name    : OAIQ844VE536
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:23:10.28851+00:00
-- url     : https://prove2.me/theorems/0b078f60-8e24-5474-8fdd-92c26baae748
-- title:
--   Definitions bundle OAIQ844VE536 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 279 declarations of OpenAI's Lean: 194 definitions and 85 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1146`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1153`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1160`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1162`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1167`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1170`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1172`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1177`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1179`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1192`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1199`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1207`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1218`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1225`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1228`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1229`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1231`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1234`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1237`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1240`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1242`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1244`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1262`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1266`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1272`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1273`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1280`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1281`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1289`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1292`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1299`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1309`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1311`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1323` and 154 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE520`, `OAIQ844VE523`, `OAIQ844VE524`, `OAIQ844VE525` and `OAIQ844VE526` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE548`, `OAIQ844VE549`, `OAIQ844VE550` and `OAIQ844VE553`.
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
import Definitions.hex_6f.hex_7b.Def_OAIQ844VE520
import Definitions.hex_e6.hex_72.Def_OAIQ844VE523
import Definitions.hex_1c.hex_d5.Def_OAIQ844VE524
import Definitions.hex_a0.hex_3e.Def_OAIQ844VE525
import Definitions.hex_d4.hex_57.Def_OAIQ844VE526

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
@[reducible] noncomputable def ec85815_5526_1_1146 :
    Nat :=
  ec85815_5526_1_1143 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1153 :
    Nat :=
  ec85815_5526_1_1142 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1160 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_1146

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1162 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_5526_1_1153

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1167 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_1

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1170 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_1

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1172 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_5526_1_1146

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1177 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1179 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_115

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1186 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31000976603972)) ec85815_5526_1_1160

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1192 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_165

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1193 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_5526_1_1177

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1199 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_165

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1200 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_1179

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1207 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1208 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_264

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1217 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_353

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1218 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_353

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1225 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_411

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1228 :
    Nat :=
  Nat.mul (nat_lit 360) ec85815_5526_1_1218

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1229 :
    Nat :=
  Nat.mul (nat_lit 350) ec85815_5526_1_1217

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1231 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_411

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1234 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_441

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1237 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_441

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1240 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_474

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1242 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_474

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1244 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_5526_1_1237

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1262 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_483

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1264 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_483

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1266 :
    Nat → Nat :=
  Nat.add ec85815_5526_1_1262

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1272 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_518

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1273 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_5526_1_1264

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1280 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_553

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1281 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_553

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1289 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_567

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1292 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_567

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1299 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_587

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1309 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_616

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1311 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_616

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1323 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_639

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1325 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_639

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1333 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_676

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1334 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_676

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1343 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_703

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1345 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_703

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1365 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_719

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1367 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_719

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1380 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_732

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1381 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_732

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1395 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_763

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1396 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_763

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1402 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_790

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1403 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_790

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1407 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_823

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1409 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_823

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1415 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_838

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1417 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_838

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1422 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_867

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1424 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_867

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1427 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_887

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1428 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_887

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1432 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_901

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1434 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_901

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1444 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_927

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1448 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_927

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1454 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_977

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1456 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_977

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1461 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_1022

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1462 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_1022

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1463 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_1456

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1464 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_5526_1_1454

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1471 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_1043

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1472 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_1043

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1478 :
    Nat :=
  Nat.mul (nat_lit 5) ec85815_5526_1_1472

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1480 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_1068

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1481 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_1068

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1489 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_1092

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1490 :
    Nat :=
  Nat.mul (nat_lit 3) ec85815_5526_1_1480

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1492 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_1481

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1493 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_1480

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1495 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_1092

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1497 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_1111

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1499 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_1111

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1505 :
    Nat :=
  ec85815_5526_1_1142 ec85815_5526_1_1122

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1506 :
    Nat :=
  ec85815_5526_1_1143 ec85815_5526_1_1122

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1510 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5526_1_1505

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1528 :
    Nat :=
  Nat.add ec85815_5526_1_1162 ec85815_5526_1_1200

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1537 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 451040182016)) ec85815_5526_1_1528

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1561 :
    Nat :=
  ec85815_5526_1_1266 ec85815_5526_1_1172

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1578 :
    Nat :=
  Nat.add ec85815_5526_1_1244 ec85815_5526_1_1231

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1593 :
    Nat :=
  ec85815_5526_1_33 ec85815_5526_1_1578

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1599 :
    Nat :=
  ec85815_5526_1_1266 ec85815_5526_1_1240

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1604 :
    Nat :=
  ec85815_5526_1_10 ec85815_5526_1_1599

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1610 :
    Nat :=
  Nat.add ec85815_5526_1_1217 ec85815_5526_1_1333

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1616 :
    Nat :=
  ec85815_5526_1_30 ec85815_5526_1_1610

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1617 :
    Nat :=
  Nat.add ec85815_5526_1_1272 ec85815_5526_1_1295

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1620 :
    Nat :=
  Nat.add ec85815_5526_1_1281 ec85815_5526_1_1292

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1624 :
    Nat :=
  Nat.add ec85815_5526_1_1402 ec85815_5526_1_1199

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1625 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1617

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1629 :
    Nat :=
  Nat.add ec85815_5526_1_1334 ec85815_5526_1_1273

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1636 :
    Nat :=
  ec85815_5526_1_30 ec85815_5526_1_1629

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1637 :
    Nat :=
  Nat.add ec85815_5526_1_1225 ec85815_5526_1_1407

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1643 :
    Nat :=
  Nat.add ec85815_5526_1_1229 ec85815_5526_1_1415

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1644 :
    Nat :=
  Nat.add ec85815_5526_1_1311 ec85815_5526_1_1323

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1646 :
    Nat :=
  ec85815_5526_1_33 ec85815_5526_1_1637

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1649 :
    Nat :=
  Nat.add ec85815_5526_1_1177 ec85815_5526_1_1454

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1651 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1643

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1654 :
    Nat :=
  Nat.add ec85815_5526_1_1380 ec85815_5526_1_1289

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1656 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 13589544952319)) ec85815_5526_1_1649

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1659 :
    Nat :=
  Nat.add ec85815_5526_1_1434 ec85815_5526_1_1228

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1661 :
    Nat :=
  Nat.add ec85815_5526_1_1167 ec85815_5526_1_1489

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1662 :
    Nat :=
  Nat.add ec85815_5526_1_1463 ec85815_5526_1_1208

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1663 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1659

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1665 :
    Nat :=
  Nat.add ec85815_5526_1_1480 ec85815_5526_1_1192

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1669 :
    Nat :=
  ec85815_5526_1_4 ec85815_5526_1_1661

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1670 :
    Nat :=
  Nat.add ec85815_5526_1_1345 ec85815_5526_1_1367

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1672 :
    Nat :=
  Nat.add ec85815_5526_1_1193 ec85815_5526_1_1493

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1674 :
    Nat :=
  ec85815_5526_1_33 ec85815_5526_1_1665

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1677 :
    Nat :=
  Nat.add ec85815_5526_1_1492 ec85815_5526_1_1207

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1678 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 53054668769)) ec85815_5526_1_1672

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1679 :
    Nat :=
  ec85815_5526_1_4 ec85815_5526_1_1677

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1681 :
    Nat :=
  Nat.add ec85815_5526_1_1396 ec85815_5526_1_1365

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1683 :
    Nat :=
  Nat.add ec85815_5526_1_1242 ec85815_5526_1_1471

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1686 :
    Nat :=
  ec85815_5526_1_10 ec85815_5526_1_1683

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1688 :
    Nat :=
  Nat.add ec85815_5526_1_1417 ec85815_5526_1_1343

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1689 :
    Nat :=
  Nat.add ec85815_5526_1_1497 ec85815_5526_1_1234

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1692 :
    Nat :=
  ec85815_5526_1_4 ec85815_5526_1_1689

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1693 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1688

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1697 :
    Nat :=
  Nat.add ec85815_5526_1_1409 ec85815_5526_1_1403

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1701 :
    Nat :=
  ec85815_5526_1_33 ec85815_5526_1_1697

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1705 :
    Nat :=
  Nat.add ec85815_5526_1_1395 ec85815_5526_1_1432

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1707 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1705

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1710 :
    Nat :=
  Nat.add ec85815_5526_1_1424 ec85815_5526_1_1427

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1717 :
    Nat :=
  Nat.add ec85815_5526_1_1422 ec85815_5526_1_1444

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1720 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1717

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1731 :
    Nat :=
  Nat.add ec85815_5526_1_1464 ec85815_5526_1_1462

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1733 :
    Nat :=
  Nat.add ec85815_5526_1_1478 ec85815_5526_1_1448

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1738 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1733

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1741 :
    Nat :=
  Nat.add ec85815_5526_1_1461 ec85815_5526_1_1490

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1744 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1741

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1748 :
    Nat :=
  Nat.add ec85815_5526_1_1495 ec85815_5526_1_1499

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1751 :
    Nat :=
  ec85815_5526_1_4 ec85815_5526_1_1748

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1753 :
    Nat :=
  Nat.add ec85815_5526_1_1620 ec85815_5526_1_1271

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1754 :
    Nat :=
  Nat.add ec85815_5526_1_1662 ec85815_5526_1_1170

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1755 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1753

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1756 :
    Nat :=
  ec85815_5526_1_4 ec85815_5526_1_1754

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1768 :
    Nat :=
  Nat.add ec85815_5526_1_1299 ec85815_5526_1_1644

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1769 :
    Nat :=
  Nat.add ec85815_5526_1_1686 ec85815_5526_1_1186

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1771 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1768

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1774 :
    Nat :=
  Nat.add ec85815_5526_1_1309 ec85815_5526_1_1654

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1775 :
    Nat :=
  Nat.add ec85815_5526_1_1510 ec85815_5526_1_1561

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1777 :
    Nat :=
  Nat.add ec85815_5526_1_1670 ec85815_5526_1_1280

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1778 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 115199)) ec85815_5526_1_1775

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1779 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1774

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1780 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1777

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1785 :
    Nat :=
  Nat.add ec85815_5526_1_1325 ec85815_5526_1_1681

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1788 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1785

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1794 :
    Nat :=
  Nat.add ec85815_5526_1_1624 ec85815_5526_1_1506

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1795 :
    Nat :=
  Nat.add ec85815_5526_1_1537 ec85815_5526_1_1593

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1797 :
    Nat :=
  ec85815_5526_1_33 ec85815_5526_1_1794

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1801 :
    Nat :=
  Nat.add ec85815_5526_1_1381 ec85815_5526_1_1710

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1805 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1801

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1813 :
    Nat :=
  Nat.add ec85815_5526_1_1604 ec85815_5526_1_1636

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1814 :
    Nat :=
  Nat.add ec85815_5526_1_1428 ec85815_5526_1_1731

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1815 :
    Nat :=
  ec85815_5526_1_46 ec85815_5526_1_1814

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1832 :
    Nat :=
  Nat.add ec85815_5526_1_1616 ec85815_5526_1_1701

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1834 :
    Nat :=
  Nat.add ec85815_5526_1_1678 ec85815_5526_1_1669

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1835 :
    Nat :=
  Nat.add ec85815_5526_1_1692 ec85815_5526_1_1646

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1844 :
    Nat :=
  Nat.add ec85815_5526_1_1651 ec85815_5526_1_1720

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1847 :
    Nat :=
  Nat.add ec85815_5526_1_1693 ec85815_5526_1_1707

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1850 :
    Nat :=
  Nat.add ec85815_5526_1_1656 ec85815_5526_1_1744

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1853 :
    Nat :=
  Nat.add ec85815_5526_1_1625 ec85815_5526_1_1755

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1858 :
    Nat :=
  Nat.add ec85815_5526_1_1679 ec85815_5526_1_1751

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1861 :
    Nat :=
  Nat.add ec85815_5526_1_1756 ec85815_5526_1_1674

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1882 :
    Nat :=
  Nat.add ec85815_5526_1_1815 ec85815_5526_1_1663

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1883 :
    Nat :=
  Nat.add ec85815_5526_1_1771 ec85815_5526_1_1779

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1888 :
    Nat :=
  Nat.add ec85815_5526_1_1769 ec85815_5526_1_1795

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1891 :
    Nat :=
  Nat.add ec85815_5526_1_1780 ec85815_5526_1_1788

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1901 :
    Nat :=
  Nat.add ec85815_5526_1_1805 ec85815_5526_1_1797

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1910 :
    Nat :=
  Nat.add ec85815_5526_1_1738 ec85815_5526_1_1850

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1921 :
    Nat :=
  Nat.add ec85815_5526_1_1813 ec85815_5526_1_1832

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1949 :
    Nat :=
  Nat.add ec85815_5526_1_1847 ec85815_5526_1_1844

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1950 :
    Nat :=
  Nat.add ec85815_5526_1_1778 ec85815_5526_1_1883

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1951 :
    Nat :=
  Nat.add ec85815_5526_1_1858 ec85815_5526_1_1835

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1956 :
    Nat :=
  Nat.add ec85815_5526_1_1834 ec85815_5526_1_1861

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2004 :
    Nat :=
  Nat.add ec85815_5526_1_1891 ec85815_5526_1_1853

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2020 :
    Nat :=
  Nat.add ec85815_5526_1_1882 ec85815_5526_1_1910

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2062 :
    Nat :=
  Nat.add ec85815_5526_1_1888 ec85815_5526_1_1921

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2070 :
    Nat :=
  Nat.add ec85815_5526_1_1901 ec85815_5526_1_1950

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2075 :
    Nat :=
  Nat.add ec85815_5526_1_1956 ec85815_5526_1_1951

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2098 :
    Nat :=
  Nat.add ec85815_5526_1_1949 ec85815_5526_1_2020

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2103 :
    Nat :=
  Nat.add ec85815_5526_1_2004 ec85815_5526_1_2070

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2107 :
    Nat :=
  Nat.add ec85815_5526_1_2062 ec85815_5526_1_2098

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2111 :
    Nat :=
  Nat.add ec85815_5526_1_2075 ec85815_5526_1_2103

omit hf hc in
theorem ec85815_5526_1_2139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f)) (Nat.add ec85815_5526_1_2107 ec85815_5526_1_2111) Bool.true → @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 459069005434532) ec85815_5526_1_1139 (Nat.add ec85815_5526_1_2107 ec85815_5526_1_2111)) Bool.true → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 459069005434532) ec85815_5526_1_1139 (ec85815_5526_1_2078 P C f) (Nat.add ec85815_5526_1_2107 ec85815_5526_1_2111)

omit hf hc in
theorem ec85815_5526_1_2147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_78 P)) ec85815_5526_1_1147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_685 P) (ec85815_5526_1_78 P))) (Nat.add ec85815_5526_1_1137 ec85815_5526_1_1147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1930 P (ec85815_5526_1_685 P) (ec85815_5526_1_78 P) ec85815_5526_1_1137 ec85815_5526_1_1147 (ec85815_5526_1_2128 P)

omit hf hc in
theorem ec85815_5526_1_2149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_811 P) ec85815_5526_1_1561 → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_729 P) (ec85815_5526_1_811 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1510 ec85815_5526_1_1561) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2090 P C f (ec85815_5526_1_729 P) (ec85815_5526_1_811 P) ec85815_5526_1_1510 ec85815_5526_1_1561 (ec85815_5526_1_2095 P C f (ec85815_5526_1_708 P) ec85815_5526_1_1505 (nat_lit 65536) (ec85815_5526_1_2084 P C f ec85815_5526_1_1122 (ec85815_5526_1_708 P) (ec85815_5526_1_2077 P C f) (ec85815_5526_1_2083 P C f)))

omit hf hc in
theorem ec85815_5526_1_2211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_565 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_837) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_837 (ec85815_5526_1_565 P C) (ec85815_5526_1_1995 P C m ν) (ec85815_5526_1_2166 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_529 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_762 ec85815_5526_1_498) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1926 P ec85815_5526_1_498 (ec85815_5526_1_529 P) (ec85815_5526_1_1696 P) (ec85815_5526_1_2217 P)

omit hf hc in
theorem ec85815_5526_1_2245 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_529 P))) (Nat.mul (nat_lit 65536) ec85815_5526_1_1033) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1938 P (ec85815_5526_1_529 P) ec85815_5526_1_1033 (nat_lit 65536) (ec85815_5526_1_2230 P)

omit hf hc in
theorem ec85815_5526_1_2255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_430 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_824) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_824 (ec85815_5526_1_430 m ν) (ec85815_5526_1_1976 P C m ν) (ec85815_5526_1_2212 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (ec85815_5526_1_617 P) ec85815_5526_1_1306 → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_561 P) (ec85815_5526_1_617 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1062 ec85815_5526_1_1306) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1932 P (ec85815_5526_1_561 P) (ec85815_5526_1_617 P) ec85815_5526_1_1062 ec85815_5526_1_1306 (ec85815_5526_1_2245 P)

omit hf hc in
theorem ec85815_5526_1_2303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_685 P) (ec85815_5526_1_78 P))) (Nat.add ec85815_5526_1_1137 ec85815_5526_1_1147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2147 P (ec85815_5526_1_1926 P ec85815_5526_1_651 (ec85815_5526_1_78 P) (ec85815_5526_1_1869 P) (ec85815_5526_1_2121 P))

omit hf hc in
theorem ec85815_5526_1_2318 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2517561785331727992) ec85815_5526_1_762 (ec85815_5526_1_1919 P)) (ec85815_5526_1_511 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_762 ec85815_5526_1_308) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1924 P ec85815_5526_1_308 (ec85815_5526_1_511 P) ec85815_5526_1_1175 (ec85815_5526_1_2295 P)

omit hf hc in
theorem ec85815_5526_1_2328 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (ec85815_5526_1_797 P) ec85815_5526_1_1123 → @Eq.{1} Real (ec85815_5526_1_797 P) (ec85815_5526_1_738 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1512 ec85815_5526_1_1123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1931 P (ec85815_5526_1_738 P) (ec85815_5526_1_797 P) ec85815_5526_1_1512 ec85815_5526_1_1123 (ec85815_5526_1_2303 P)

omit hf hc in
theorem ec85815_5526_1_2343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) ec85815_5526_1_220 ec85815_5526_1_834 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_511 P) ec85815_5526_1_220) (Nat.add ec85815_5526_1_900 ec85815_5526_1_834) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1935 P (ec85815_5526_1_511 P) ec85815_5526_1_220 ec85815_5526_1_900 ec85815_5526_1_834 (ec85815_5526_1_2318 P)

omit hf hc in
theorem ec85815_5526_1_2352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1191 ec85815_5526_1_1071) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2316 P (ec85815_5526_1_2024 P)

omit hf hc in
theorem ec85815_5526_1_2382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 12421043453951999)) ec85815_5526_1_1509) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1509 Bool.false (nat_lit 12421043453951999) (ec85815_5526_1_2352 P)

omit hf hc in
theorem ec85815_5526_1_2409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1675 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1516 ec85815_5526_1_1675) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1516 ec85815_5526_1_1675 Bool.false Bool.false (ec85815_5526_1_2382 P)

omit hf hc in
theorem ec85815_5526_1_2478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_78 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_724) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_724 (ec85815_5526_1_78 P) (ec85815_5526_1_1912 P C m ν) (ec85815_5526_1_2430 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_702) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_702 (ec85815_5526_1_691 P) (ec85815_5526_1_1898 P C m ν) (ec85815_5526_1_2477 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec85815_5526_1_797 P) (ec85815_5526_1_738 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1512 ec85815_5526_1_1123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2328 P (ec85815_5526_1_2152 P)

omit hf hc in
theorem ec85815_5526_1_2572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1512 ec85815_5526_1_1123) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2568 P (ec85815_5526_1_1587 P)

omit hf hc in
theorem ec85815_5526_1_2582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_472 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_642) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_642 (ec85815_5526_1_472 m ν) (ec85815_5526_1_1879 P C m ν) (ec85815_5526_1_2550 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2592 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1668) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1668 Bool.false (nat_lit 65535) (ec85815_5526_1_2572 P)

omit hf hc in
theorem ec85815_5526_1_2615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_133 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_619) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_619 (ec85815_5526_1_133 ν) (ec85815_5526_1_1867 P C m ν) (ec85815_5526_1_2583 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_129 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_589) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_589 (ec85815_5526_1_129 m) (ec85815_5526_1_1860 P C m ν) (ec85815_5526_1_2616 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_189 P C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_564) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_564 (ec85815_5526_1_189 P C) (ec85815_5526_1_1848 P C m ν) (ec85815_5526_1_2635 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_783 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec85815_5526_1_954 ec85815_5526_1_549) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2044 P C m ν ec85815_5526_1_549 (ec85815_5526_1_783 P) (ec85815_5526_1_1820 P C m ν) (ec85815_5526_1_2662 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_783 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_549) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_549 (ec85815_5526_1_783 P) (ec85815_5526_1_1820 P C m ν) (ec85815_5526_1_2662 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2709 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_937 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_525) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_525 (ec85815_5526_1_937 P C) (ec85815_5526_1_1786 P C m ν) (ec85815_5526_1_2685 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_1928 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_511 P) ec85815_5526_1_220) (Nat.add ec85815_5526_1_900 ec85815_5526_1_834) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2343 P (ec85815_5526_1_2440 P)

omit hf hc in
theorem ec85815_5526_1_2772 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_69 ec85815_5526_1_1427 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_550 f) ec85815_5526_1_69) (Nat.add ec85815_5526_1_1424 ec85815_5526_1_1427) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2087 P C f (ec85815_5526_1_550 f) ec85815_5526_1_69 ec85815_5526_1_1424 ec85815_5526_1_1427 (ec85815_5526_1_2735 P C f)

omit hf hc in
theorem ec85815_5526_1_2887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2520173762854780928) ec85815_5526_1_954 (ec85815_5526_1_2023 P C m ν)) (ec85815_5526_1_511 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec85815_5526_1_954 ec85815_5526_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2045 P C m ν ec85815_5526_1_114 (ec85815_5526_1_511 P) ec85815_5526_1_725 (ec85815_5526_1_2868 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec85815_5526_1_79) ec85815_5526_1_1199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_167 P) ec85815_5526_1_79)) (Nat.add ec85815_5526_1_1402 ec85815_5526_1_1199) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2096 P C f (ec85815_5526_1_167 P) ec85815_5526_1_79 ec85815_5526_1_1402 ec85815_5526_1_1199 (ec85815_5526_1_2878 P C f)

omit hf hc in
theorem ec85815_5526_1_2915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1516 ec85815_5526_1_1675) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2409 P (ec85815_5526_1_2592 P)

omit hf hc in
theorem ec85815_5526_1_2944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_78 P) ec85815_5526_1_1365 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_685 P) (ec85815_5526_1_78 P)) (Nat.add ec85815_5526_1_1396 ec85815_5526_1_1365) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2087 P C f (ec85815_5526_1_685 P) (ec85815_5526_1_78 P) ec85815_5526_1_1396 ec85815_5526_1_1365 (ec85815_5526_1_2924 P C f)

omit hf hc in
theorem ec85815_5526_1_2968 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_189 P C) ec85815_5526_1_1289 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_861 f) (ec85815_5526_1_189 P C)) (Nat.add ec85815_5526_1_1380 ec85815_5526_1_1289) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2087 P C f (ec85815_5526_1_861 f) (ec85815_5526_1_189 P C) ec85815_5526_1_1380 ec85815_5526_1_1289 (ec85815_5526_1_2952 P C f)

omit hf hc in
theorem ec85815_5526_1_2969 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_550 f) ec85815_5526_1_69) ec85815_5526_1_1710 → @Eq.{1} Real (ec85815_5526_1_861 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_550 f) ec85815_5526_1_69) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1381 ec85815_5526_1_1710) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2092 P C f (ec85815_5526_1_861 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_550 f) ec85815_5526_1_69) ec85815_5526_1_1381 ec85815_5526_1_1710 (ec85815_5526_1_2951 P C f)

omit hf hc in
theorem ec85815_5526_1_2977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_561 P) (ec85815_5526_1_617 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1062 ec85815_5526_1_1306) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2270 P (ec85815_5526_1_2751 P)

omit hf hc in
theorem ec85815_5526_1_2978 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1062 ec85815_5526_1_1306) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2977 P (ec85815_5526_1_693 P)

omit hf hc in
theorem ec85815_5526_1_2984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.mul (Nat.succ (nat_lit 631766939)) ec85815_5526_1_1553) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1929 P ec85815_5526_1_1553 Bool.true (nat_lit 631766939) (ec85815_5526_1_2978 P)

omit hf hc in
theorem ec85815_5526_1_2994 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) ec85815_5526_1_1808 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1564 ec85815_5526_1_1808) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_1933 P ec85815_5526_1_1564 ec85815_5526_1_1808 Bool.true Bool.false (ec85815_5526_1_2984 P)

omit hf hc in
theorem ec85815_5526_1_3044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_738 P) ec85815_5526_1_1681 → @Eq.{1} Real (ec85815_5526_1_797 P) (ec85815_5526_1_738 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1325 ec85815_5526_1_1681) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2092 P C f (ec85815_5526_1_797 P) (ec85815_5526_1_738 P) ec85815_5526_1_1325 ec85815_5526_1_1681 (ec85815_5526_1_3023 P C f)

omit hf hc in
theorem ec85815_5526_1_3053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_797 P) ec85815_5526_1_1323 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_1045 P C f) (ec85815_5526_1_797 P)) (Nat.add ec85815_5526_1_1311 ec85815_5526_1_1323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2087 P C f (ec85815_5526_1_1045 P C f) (ec85815_5526_1_797 P) ec85815_5526_1_1311 ec85815_5526_1_1323 (ec85815_5526_1_3047 P C f)

omit hf hc in
theorem ec85815_5526_1_3054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_861 f) (ec85815_5526_1_189 P C)) ec85815_5526_1_1654 → @Eq.{1} Real (ec85815_5526_1_1045 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_861 f) (ec85815_5526_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1309 ec85815_5526_1_1654) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2092 P C f (ec85815_5526_1_1045 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_861 f) (ec85815_5526_1_189 P C)) ec85815_5526_1_1309 ec85815_5526_1_1654 (ec85815_5526_1_3046 P C f)

omit hf hc in
theorem ec85815_5526_1_3070 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_1045 P C f) (ec85815_5526_1_797 P)) ec85815_5526_1_1644 → @Eq.{1} Real (ec85815_5526_1_1372 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_1045 P C f) (ec85815_5526_1_797 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1299 ec85815_5526_1_1644) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2092 P C f (ec85815_5526_1_1372 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_1045 P C f) (ec85815_5526_1_797 P)) ec85815_5526_1_1299 ec85815_5526_1_1644 (ec85815_5526_1_3055 P C f)

omit hf hc in
theorem ec85815_5526_1_3085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_189 P C)) ec85815_5526_1_1292 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C))) (Nat.add ec85815_5526_1_1281 ec85815_5526_1_1292) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2096 P C f (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C) ec85815_5526_1_1281 ec85815_5526_1_1292 (ec85815_5526_1_3079 P C f)

omit hf hc in
theorem ec85815_5526_1_3092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_550 f) ec85815_5526_1_69) (Nat.add ec85815_5526_1_1424 ec85815_5526_1_1427) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2772 P C f (ec85815_5526_1_2686 P C f)

omit hf hc in
theorem ec85815_5526_1_3096 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_1372 P C f) ec85815_5526_1_1295 → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_937 P C) (ec85815_5526_1_1372 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1272 ec85815_5526_1_1295) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2090 P C f (ec85815_5526_1_937 P C) (ec85815_5526_1_1372 P C f) ec85815_5526_1_1272 ec85815_5526_1_1295 (ec85815_5526_1_3086 P C f)

omit hf hc in
theorem ec85815_5526_1_3105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) ec85815_5526_1_220 ec85815_5526_1_1172 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_701 P) ec85815_5526_1_220) (Nat.add ec85815_5526_1_1262 ec85815_5526_1_1172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2087 P C f (ec85815_5526_1_701 P) ec85815_5526_1_220 ec85815_5526_1_1262 ec85815_5526_1_1172 (ec85815_5526_1_3094 P C f)

omit hf hc in
theorem ec85815_5526_1_3201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5526_1_134) (Nat.mul (nat_lit 1048576) ec85815_5526_1_1146) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2086 P C f ec85815_5526_1_134 ec85815_5526_1_1146 (nat_lit 1048576) (ec85815_5526_1_3192 P C f)

omit hf hc in
theorem ec85815_5526_1_3237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1564 ec85815_5526_1_1808) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2994 P (ec85815_5526_1_2915 P)

omit hf hc in
theorem ec85815_5526_1_3240 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_685 P) (ec85815_5526_1_78 P)) (Nat.add ec85815_5526_1_1396 ec85815_5526_1_1365) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2944 P C f (ec85815_5526_1_2974 P C f)

omit hf hc in
theorem ec85815_5526_1_3282 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_861 f) (ec85815_5526_1_189 P C)) (Nat.add ec85815_5526_1_1380 ec85815_5526_1_1289) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2968 P C f (ec85815_5526_1_3068 P C f)

omit hf hc in
theorem ec85815_5526_1_3290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_1045 P C f) (ec85815_5526_1_797 P)) (Nat.add ec85815_5526_1_1311 ec85815_5526_1_1323) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3053 P C f (ec85815_5526_1_3021 P C f)

omit hf hc in
theorem ec85815_5526_1_3292 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_861 f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_550 f) ec85815_5526_1_69) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1381 ec85815_5526_1_1710) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2969 P C f (ec85815_5526_1_3092 P C f)

omit hf hc in
theorem ec85815_5526_1_3294 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1381 ec85815_5526_1_1710) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_3292 P C f ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec85815_5526_1_849 f) (ec85815_5526_1_526 f) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec85815_5526_1_494 (ec85815_5526_1_526 f) Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))) (@Eq.refl.{1} Bool Bool.true)).1 ((ec85815_5526_1_506 f).2.1 ((ec85815_5526_1_369 f).1 (ec85815_5526_1_1502 P f hf))))

omit hf hc in
theorem ec85815_5526_1_3299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1801) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1801 Bool.false (nat_lit 2559) (ec85815_5526_1_3294 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1797 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1805 ec85815_5526_1_1797) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1805 ec85815_5526_1_1797 Bool.false Bool.false (ec85815_5526_1_3299 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_167 P) ec85815_5526_1_79)) (Nat.add ec85815_5526_1_1402 ec85815_5526_1_1199) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2903 P C f (ec85815_5526_1_3156 P C f)

omit hf hc in
theorem ec85815_5526_1_3309 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_708 P) ec85815_5526_1_1506 → @Eq.{1} Real (ec85815_5526_1_708 P) (ec85815_5526_1_372 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1624 ec85815_5526_1_1506) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_372 P) (ec85815_5526_1_708 P) ec85815_5526_1_1624 ec85815_5526_1_1506 (ec85815_5526_1_3303 P C f)

omit hf hc in
theorem ec85815_5526_1_3319 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_783 P) (ec85815_5526_1_189 P C))) (Nat.add ec85815_5526_1_1281 ec85815_5526_1_1292) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3085 P C f (ec85815_5526_1_3067 P C f)

omit hf hc in
theorem ec85815_5526_1_3320 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_937 P C) (ec85815_5526_1_1372 P C f) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1272 ec85815_5526_1_1295) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3096 P C f (ec85815_5526_1_3057 P C f)

omit hf hc in
theorem ec85815_5526_1_3322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_708 P) (ec85815_5526_1_372 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1624 ec85815_5526_1_1506) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3309 P C f (ec85815_5526_1_2085 P C f ec85815_5526_1_1122 (ec85815_5526_1_708 P) (ec85815_5526_1_2077 P C f) (ec85815_5526_1_2083 P C f))

omit hf hc in
theorem ec85815_5526_1_3323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (ec85815_5526_1_937 P C) ec85815_5526_1_1271 → @Eq.{1} Real (ec85815_5526_1_937 P C) (ec85815_5526_1_895 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1620 ec85815_5526_1_1271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2093 P C f (ec85815_5526_1_895 P C) (ec85815_5526_1_937 P C) ec85815_5526_1_1620 ec85815_5526_1_1271 (ec85815_5526_1_3319 P C f)

omit hf hc in
theorem ec85815_5526_1_3326 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1624 ec85815_5526_1_1506) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3322 P C f (ec85815_5526_1_2079 P)

omit hf hc in
theorem ec85815_5526_1_3330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 7549747199)) ec85815_5526_1_1794) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1794 Bool.false (nat_lit 7549747199) (ec85815_5526_1_3326 P C f)

omit hf hc in
theorem ec85815_5526_1_3356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2082 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_701 P) ec85815_5526_1_220) (Nat.add ec85815_5526_1_1262 ec85815_5526_1_1172) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3105 P C f (ec85815_5526_1_3201 P C f)

omit hf hc in
theorem ec85815_5526_1_3362 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_729 P) (ec85815_5526_1_811 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1510 ec85815_5526_1_1561) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2149 P C f (ec85815_5526_1_3356 P C f)

omit hf hc in
theorem ec85815_5526_1_3364 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1510 ec85815_5526_1_1561) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3362 P C f (ec85815_5526_1_2080 P)

omit hf hc in
theorem ec85815_5526_1_3366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 115199)) ec85815_5526_1_1775) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1775 Bool.true (nat_lit 115199) (ec85815_5526_1_3364 P C f)

omit hf hc in
theorem ec85815_5526_1_3371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1883 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1778 ec85815_5526_1_1883) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1778 ec85815_5526_1_1883 Bool.true Bool.false (ec85815_5526_1_3366 P C f)

omit hf hc in
theorem ec85815_5526_1_3375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_1045 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_861 f) (ec85815_5526_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1309 ec85815_5526_1_1654) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3054 P C f (ec85815_5526_1_3282 P C f)

omit hf hc in
theorem ec85815_5526_1_3382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_1372 P C f) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_1045 P C f) (ec85815_5526_1_797 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1299 ec85815_5526_1_1644) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3070 P C f (ec85815_5526_1_3290 P C f)

omit hf hc in
theorem ec85815_5526_1_3396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), @Eq.{1} Real (ec85815_5526_1_937 P C) (ec85815_5526_1_895 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1620 ec85815_5526_1_1271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3323 P C f (ec85815_5526_1_3087 P C f)

omit hf hc in
theorem ec85815_5526_1_3398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1620 ec85815_5526_1_1271) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_3396 P C f (ec85815_5526_1_1762 P C)

omit hf hc in
theorem ec85815_5526_1_3400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.mul (Nat.succ (nat_lit 2559)) ec85815_5526_1_1753) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) ↦ ec85815_5526_1_2089 P C f ec85815_5526_1_1753 Bool.false (nat_lit 2559) (ec85815_5526_1_3398 P C f)

omit hf hc in
theorem ec85815_5526_1_3411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1805 ec85815_5526_1_1797) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_3301 P C f hf (ec85815_5526_1_3330 P C f)

omit hf hc in
theorem ec85815_5526_1_3412 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) ec85815_5526_1_1950 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2082 P C f) (Nat.add ec85815_5526_1_1901 ec85815_5526_1_1950) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (f : Real) (hf : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.InterpolationScale P f) ↦ ec85815_5526_1_2091 P C f ec85815_5526_1_1901 ec85815_5526_1_1950 Bool.false Bool.true (ec85815_5526_1_3411 P C f hf)

omit hf hc in
theorem ec85815_5526_1_3473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec82752_1634_1_1340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec82752_1634_1_350 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P)

theorem ec82752_1634_1_1343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_350 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P)

theorem ec82752_1634_1_1344 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P) ec82752_1634_1_350 (ec82752_1634_1_1334 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 128) ec82752_1634_1_350 (ec82752_1634_1_1334 P)

theorem ec82752_1634_1_1345 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1342 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1342 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec82752_1634_1_1342 P)

theorem ec82752_1634_1_1346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1342 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec82752_1634_1_1342 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec82752_1634_1_1342 P)

theorem ec82752_1634_1_1347 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec82752_1634_1_1342 P)

theorem ec82752_1634_1_1351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1342 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec82752_1634_1_1342 P)

theorem ec82752_1634_1_1896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (i : Fin (ec82752_1634_1_4 P)) (z : Int), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_1873 P i)) (@OAI.NumberTheory.ABC.Decoder.simple.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing k z)) (@OAI.NumberTheory.ABC.Decoder.simple.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) k (@Int.cast.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@AddGroupWithOne.toIntCast.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@Ring.toAddGroupWithOne.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@CommRing.toRing.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec82752_1634_1_1873 P i) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))))) z)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Fin (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)) (i : Fin (ec82752_1634_1_4 P)) ↦ @OAI.NumberTheory.ABC.Effective.Fold.reduceHom_simple (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ec82752_1634_1_1873 P i) k

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end


