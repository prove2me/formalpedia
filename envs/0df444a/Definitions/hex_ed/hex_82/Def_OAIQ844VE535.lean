-- Prove2me | Definitions.hex_ed.hex_82.Def_OAIQ844VE535
-- name    : OAIQ844VE535
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T05:22:27.081391+00:00
-- url     : https://prove2.me/theorems/ed82656c-ad01-5249-87a6-4b99be7a0cae
-- title:
--   Definitions bundle OAIQ844VE535 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 240 declarations of OpenAI's Lean: 148 definitions and 92 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_554`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad.ec82752_1634_1_652`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1010`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1017`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1027`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1028`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1030`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1035`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1047`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1067`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1076`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1078`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1091`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1103`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1107`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1140`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1141`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1144`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1168`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1171`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1173`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1180`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1184`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1187`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1194`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1201`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1206`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1220`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_5526_1_1226` and 108 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE520`, `OAIQ844VE523`, `OAIQ844VE524` and `OAIQ844VE525` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE543`, `OAIQ844VE546`, `OAIQ844VE548` and `OAIQ844VE553`.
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
@[reducible] noncomputable def ec85815_5526_1_1010 :
    Nat :=
  ec85815_5526_1_998 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1017 :
    Nat :=
  ec85815_5526_1_986 (nat_lit 1)

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1027 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_1010

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1028 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_26

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1030 :
    Nat :=
  Nat.mul (nat_lit 69) ec85815_5526_1_1017

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1035 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_26

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1047 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec85815_5526_1_1010

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1053 :
    Nat :=
  Nat.mul (nat_lit 100) ec85815_5526_1_1035

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1065 :
    Nat :=
  Nat.mul (nat_lit 594) ec85815_5526_1_1028

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1067 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_114

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1076 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 170254828934529023)) ec85815_5526_1_1027

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1078 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_172

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1091 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_172

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1103 :
    Nat :=
  Nat.mul (nat_lit 10000) ec85815_5526_1_1091

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1106 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_254

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1107 :
    Nat :=
  Nat.mul (nat_lit 350) ec85815_5526_1_1078

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1119 :
    Nat :=
  Nat.add (nat_lit 0) ec85815_5526_1_1106

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1126 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_344

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1140 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_391

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1141 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_391

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1144 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32766)) ec85815_5526_1_1119

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1149 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5526_1_1140

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1150 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_432

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1154 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_432

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1168 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_468

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1171 :
    Nat :=
  Nat.mul (nat_lit 300) ec85815_5526_1_1150

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1173 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_468

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1180 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_500

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1184 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_500

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1187 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_525

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1194 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_525

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1201 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_549

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1206 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_549

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1210 :
    Nat :=
  Nat.mul (nat_lit 65536) ec85815_5526_1_1194

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1219 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_564

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1220 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_564

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1221 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_589

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1226 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_589

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1230 :
    Nat :=
  Nat.mul (nat_lit 2) ec85815_5526_1_1219

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1235 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_619

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1239 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_619

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1245 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_642

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1246 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_642

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1256 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_673

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1263 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_673

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1270 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_702

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1275 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_702

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1282 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_724

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1283 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_724

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1286 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_735

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1294 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_735

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1300 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_768

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1301 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_768

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1307 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_793

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1312 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_793

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1320 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_824

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1327 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_824

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1332 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_837

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1337 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_837

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1344 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_864

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1347 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_864

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1375 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_891

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1376 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_891

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1382 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_1376

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1384 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_905

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1385 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_905

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1391 :
    Nat :=
  ec85815_5526_1_986 ec85815_5526_1_920

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1393 :
    Nat :=
  ec85815_5526_1_998 ec85815_5526_1_920

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1400 :
    Nat :=
  Nat.mul (nat_lit 256) ec85815_5526_1_1393

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1401 :
    Nat :=
  Nat.mul (nat_lit 6) ec85815_5526_1_1391

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1436 :
    Nat :=
  Nat.add ec85815_5526_1_1030 ec85815_5526_1_1053

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1439 :
    Nat :=
  Nat.add ec85815_5526_1_1067 ec85815_5526_1_1047

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1451 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2477072056319999)) ec85815_5526_1_1436

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1457 :
    Nat :=
  Nat.add ec85815_5526_1_1106 ec85815_5526_1_1047

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1515 :
    Nat :=
  Nat.add ec85815_5526_1_1103 ec85815_5526_1_1184

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1519 :
    Nat :=
  Nat.add ec85815_5526_1_1171 ec85815_5526_1_1141

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1520 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1515

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1522 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41446434406399)) ec85815_5526_1_1519

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1527 :
    Nat :=
  Nat.add ec85815_5526_1_1180 ec85815_5526_1_1173

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1531 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1527

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1554 :
    Nat :=
  Nat.add ec85815_5526_1_1206 ec85815_5526_1_1220

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1556 :
    Nat :=
  Nat.add ec85815_5526_1_1107 ec85815_5526_1_1286

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1563 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1556

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1567 :
    Nat :=
  Nat.add ec85815_5526_1_1028 ec85815_5526_1_1375

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1569 :
    Nat :=
  Nat.add ec85815_5526_1_1168 ec85815_5526_1_1283

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1573 :
    Nat :=
  Nat.add ec85815_5526_1_1226 ec85815_5526_1_1239

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1574 :
    Nat :=
  Nat.add ec85815_5526_1_1221 ec85815_5526_1_1235

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1576 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 74603581931519999)) ec85815_5526_1_1567

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1577 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1569

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1581 :
    Nat :=
  Nat.add ec85815_5526_1_1307 ec85815_5526_1_1154

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1589 :
    Nat :=
  Nat.add ec85815_5526_1_1263 ec85815_5526_1_1230

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1594 :
    Nat :=
  ec85815_5526_1_28 ec85815_5526_1_1581

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1596 :
    Nat :=
  Nat.add ec85815_5526_1_1065 ec85815_5526_1_1400

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1598 :
    Nat :=
  ec85815_5526_1_41 ec85815_5526_1_1589

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1601 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 291420241919999)) ec85815_5526_1_1596

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1609 :
    Nat :=
  Nat.add ec85815_5526_1_1275 ec85815_5526_1_1282

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1613 :
    Nat :=
  Nat.add ec85815_5526_1_1294 ec85815_5526_1_1270

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1618 :
    Nat :=
  Nat.add ec85815_5526_1_1076 ec85815_5526_1_1451

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1619 :
    Nat :=
  Nat.add ec85815_5526_1_1246 ec85815_5526_1_1327

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1622 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1613

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1626 :
    Nat :=
  ec85815_5526_1_41 ec85815_5526_1_1619

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1627 :
    Nat :=
  Nat.add ec85815_5526_1_1332 ec85815_5526_1_1256

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1630 :
    Nat :=
  Nat.add ec85815_5526_1_1149 ec85815_5526_1_1439

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1631 :
    Nat :=
  ec85815_5526_1_41 ec85815_5526_1_1627

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1632 :
    Nat :=
  Nat.add ec85815_5526_1_1301 ec85815_5526_1_1312

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1635 :
    Nat :=
  ec85815_5526_1_31 ec85815_5526_1_1630

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1639 :
    Nat :=
  ec85815_5526_1_28 ec85815_5526_1_1632

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1648 :
    Nat :=
  Nat.add ec85815_5526_1_1347 ec85815_5526_1_1300

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1653 :
    Nat :=
  Nat.add ec85815_5526_1_1320 ec85815_5526_1_1337

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1655 :
    Nat :=
  ec85815_5526_1_28 ec85815_5526_1_1648

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1658 :
    Nat :=
  Nat.add ec85815_5526_1_1210 ec85815_5526_1_1457

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1660 :
    Nat :=
  ec85815_5526_1_41 ec85815_5526_1_1653

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1682 :
    Nat :=
  Nat.add ec85815_5526_1_1382 ec85815_5526_1_1385

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1687 :
    Nat :=
  Nat.add ec85815_5526_1_1401 ec85815_5526_1_1384

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1694 :
    Nat :=
  ec85815_5526_1_28 ec85815_5526_1_1687

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1709 :
    Nat :=
  Nat.add ec85815_5526_1_1126 ec85815_5526_1_1574

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1711 :
    Nat :=
  Nat.add ec85815_5526_1_1554 ec85815_5526_1_1187

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1714 :
    Nat :=
  ec85815_5526_1_41 ec85815_5526_1_1709

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1716 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1711

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1719 :
    Nat :=
  Nat.add ec85815_5526_1_1594 ec85815_5526_1_1144

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1732 :
    Nat :=
  Nat.add ec85815_5526_1_1573 ec85815_5526_1_1245

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1737 :
    Nat :=
  ec85815_5526_1_41 ec85815_5526_1_1732

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1743 :
    Nat :=
  Nat.add ec85815_5526_1_1609 ec85815_5526_1_1201

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1747 :
    Nat :=
  ec85815_5526_1_35 ec85815_5526_1_1743

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1770 :
    Nat :=
  Nat.add ec85815_5526_1_1522 ec85815_5526_1_1531

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1787 :
    Nat :=
  Nat.add ec85815_5526_1_1520 ec85815_5526_1_1598

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1790 :
    Nat :=
  Nat.add ec85815_5526_1_1682 ec85815_5526_1_1344

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1793 :
    Nat :=
  ec85815_5526_1_28 ec85815_5526_1_1790

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1806 :
    Nat :=
  Nat.add ec85815_5526_1_1622 ec85815_5526_1_1563

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1810 :
    Nat :=
  Nat.add ec85815_5526_1_1639 ec85815_5526_1_1577

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1819 :
    Nat :=
  Nat.add ec85815_5526_1_1658 ec85815_5526_1_1618

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1826 :
    Nat :=
  Nat.add ec85815_5526_1_1694 ec85815_5526_1_1601

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1840 :
    Nat :=
  Nat.add ec85815_5526_1_1631 ec85815_5526_1_1714

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1842 :
    Nat :=
  Nat.add ec85815_5526_1_1635 ec85815_5526_1_1719

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1843 :
    Nat :=
  Nat.add ec85815_5526_1_1660 ec85815_5526_1_1716

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1859 :
    Nat :=
  Nat.add ec85815_5526_1_1793 ec85815_5526_1_1576

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1866 :
    Nat :=
  Nat.add ec85815_5526_1_1737 ec85815_5526_1_1747

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1889 :
    Nat :=
  Nat.add ec85815_5526_1_1626 ec85815_5526_1_1840

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1899 :
    Nat :=
  Nat.add ec85815_5526_1_1787 ec85815_5526_1_1806

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1906 :
    Nat :=
  Nat.add ec85815_5526_1_1655 ec85815_5526_1_1859

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1917 :
    Nat :=
  Nat.add ec85815_5526_1_1826 ec85815_5526_1_1810

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_1978 :
    Nat :=
  Nat.add ec85815_5526_1_1866 ec85815_5526_1_1843

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2018 :
    Nat :=
  Nat.add ec85815_5526_1_1889 ec85815_5526_1_1899

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2061 :
    Nat :=
  Nat.add ec85815_5526_1_1842 ec85815_5526_1_1978

omit hf hc in
theorem ec85815_5526_1_2064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) ec85815_5526_1_1058 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2030 P C i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul n ec85815_5526_1_1058) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) ↦ ec85815_5526_1_2033 P C i (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1058

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2065 :
    Nat :=
  Nat.add ec85815_5526_1_1906 ec85815_5526_1_1917

omit hf hc in
@[reducible] noncomputable def ec85815_5526_1_2105 :
    Nat :=
  Nat.add ec85815_5526_1_2065 ec85815_5526_1_2061

omit hf hc in
theorem ec85815_5526_1_2148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec85815_5526_1_71)) (Nat.mul (nat_lit 6) ec85815_5526_1_1376) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2053 P C m ν ec85815_5526_1_71 ec85815_5526_1_1376 (nat_lit 6) (ec85815_5526_1_2044 P C m ν ec85815_5526_1_891 ec85815_5526_1_71 (ec85815_5526_1_2009 P C m ν) (ec85815_5526_1_2120 P C m ν))

omit hf hc in
theorem ec85815_5526_1_2165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_1928 P) (Nat.add ec85815_5526_1_1178 ec85815_5526_1_1195) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec85815_5526_1_2143 P (ec85815_5526_1_2022 P)

omit hf hc in
theorem ec85815_5526_1_2193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_594 ec85815_5526_1_1300 → @Eq.{1} Real ec85815_5526_1_594 ec85815_5526_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1347 ec85815_5526_1_1300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2052 P C m ν ec85815_5526_1_65 ec85815_5526_1_594 ec85815_5526_1_1347 ec85815_5526_1_1300 (ec85815_5526_1_2167 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2237 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_576 P C) ec85815_5526_1_1256 → @Eq.{1} Real (ec85815_5526_1_565 P C) (ec85815_5526_1_576 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1332 ec85815_5526_1_1256) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2056 P C m ν (ec85815_5526_1_565 P C) (ec85815_5526_1_576 P C) ec85815_5526_1_1332 ec85815_5526_1_1256 (ec85815_5526_1_2213 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_691 P) ec85815_5526_1_1270 → @Eq.{1} Real (ec85815_5526_1_691 P) (ec85815_5526_1_633 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1294 ec85815_5526_1_1270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2052 P C m ν (ec85815_5526_1_633 P) (ec85815_5526_1_691 P) ec85815_5526_1_1294 ec85815_5526_1_1270 (ec85815_5526_1_2432 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2578 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_5526_1_189 P C)) ec85815_5526_1_1230 → @Eq.{1} Real (ec85815_5526_1_576 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_5526_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1263 ec85815_5526_1_1230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2056 P C m ν (ec85815_5526_1_576 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_5526_1_189 P C)) ec85815_5526_1_1263 ec85815_5526_1_1230 (ec85815_5526_1_2551 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_430 m ν) ec85815_5526_1_1327 → @Eq.{1} Real (ec85815_5526_1_430 m ν) (ec85815_5526_1_472 m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1246 ec85815_5526_1_1327) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2052 P C m ν (ec85815_5526_1_472 m ν) (ec85815_5526_1_430 m ν) ec85815_5526_1_1246 ec85815_5526_1_1327 (ec85815_5526_1_2584 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real ec85815_5526_1_594 ec85815_5526_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1347 ec85815_5526_1_1300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2193 P C m ν (ec85815_5526_1_2373 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1347 ec85815_5526_1_1300) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2622 P C m ν ec85815_5526_1_911

omit hf hc in
theorem ec85815_5526_1_2643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 12433930321919999)) ec85815_5526_1_1648) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1648 Bool.false (nat_lit 12433930321919999) (ec85815_5526_1_2623 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_133 ν) ec85815_5526_1_1235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_129 m) (ec85815_5526_1_133 ν)) (Nat.add ec85815_5526_1_1221 ec85815_5526_1_1235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2050 P C m ν (ec85815_5526_1_129 m) (ec85815_5526_1_133 ν) ec85815_5526_1_1221 ec85815_5526_1_1235 (ec85815_5526_1_2634 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1859 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1655 ec85815_5526_1_1859) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1655 ec85815_5526_1_1859 Bool.false Bool.false (ec85815_5526_1_2643 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_5526_1_189 P C)) (Nat.mul (nat_lit 2) ec85815_5526_1_1219) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2057 P C m ν (ec85815_5526_1_189 P C) ec85815_5526_1_1219 (nat_lit 2) (ec85815_5526_1_2660 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec85815_5526_1_937 P C))) (Nat.mul (nat_lit 65536) ec85815_5526_1_1194) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2053 P C m ν (ec85815_5526_1_937 P C) ec85815_5526_1_1194 (nat_lit 65536) (ec85815_5526_1_2707 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_1069 P C) ec85815_5526_1_1457 → @LT.lt.{0} Real Real.instLT (ec85815_5526_1_991 P C) (ec85815_5526_1_1069 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1210 ec85815_5526_1_1457) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2059 P C m ν (ec85815_5526_1_991 P C) (ec85815_5526_1_1069 P C) ec85815_5526_1_1210 ec85815_5526_1_1457 (ec85815_5526_1_2730 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_635 P) ec85815_5526_1_1173 → @Eq.{1} Real (ec85815_5526_1_635 P) (ec85815_5526_1_606 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1180 ec85815_5526_1_1173) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2052 P C m ν (ec85815_5526_1_606 P) (ec85815_5526_1_635 P) ec85815_5526_1_1180 ec85815_5526_1_1173 (ec85815_5526_1_2733 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real (ec85815_5526_1_565 P C) (ec85815_5526_1_576 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1332 ec85815_5526_1_1256) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2237 P C m ν (ec85815_5526_1_2552 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2775 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1332 ec85815_5526_1_1256) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2774 P C m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec85815_5526_1_537 P C) (ec85815_5526_1_545 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec85815_5526_1_3 P C) ec85815_5526_1_81))

omit hf hc in
theorem ec85815_5526_1_2798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 32767)) ec85815_5526_1_1627) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1627 Bool.false (nat_lit 32767) (ec85815_5526_1_2775 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec85815_5526_1_103 P))) (Nat.mul (nat_lit 300) ec85815_5526_1_1150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2053 P C m ν (ec85815_5526_1_103 P) ec85815_5526_1_1150 (nat_lit 300) (ec85815_5526_1_2781 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_529 P) ec85815_5526_1_1141 → @Eq.{1} Real (ec85815_5526_1_529 P) (ec85815_5526_1_166 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1171 ec85815_5526_1_1141) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2052 P C m ν (ec85815_5526_1_166 P) (ec85815_5526_1_529 P) ec85815_5526_1_1171 ec85815_5526_1_1141 (ec85815_5526_1_2799 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1714 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1631 ec85815_5526_1_1714) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1631 ec85815_5526_1_1714 Bool.false Bool.false (ec85815_5526_1_2798 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real (ec85815_5526_1_430 m ν) (ec85815_5526_1_472 m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1246 ec85815_5526_1_1327) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2609 P C m ν (ec85815_5526_1_2256 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1246 ec85815_5526_1_1327) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2839 P C m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec85815_5526_1_375 m ν) (ec85815_5526_1_448 m ν) (ec85815_5526_1_53 m ν))

omit hf hc in
theorem ec85815_5526_1_2854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_404 m ν) ec85815_5526_1_1574 → @Eq.{1} Real (ec85815_5526_1_467 m ν) (ec85815_5526_1_404 m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1126 ec85815_5526_1_1574) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2056 P C m ν (ec85815_5526_1_467 m ν) (ec85815_5526_1_404 m ν) ec85815_5526_1_1126 ec85815_5526_1_1574 (ec85815_5526_1_2825 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 32767)) ec85815_5526_1_1619) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1619 Bool.false (nat_lit 32767) (ec85815_5526_1_2840 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2873 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_220 ec85815_5526_1_1047 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C) ec85815_5526_1_220) (Nat.add ec85815_5526_1_1106 ec85815_5526_1_1047) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2050 P C m ν (ec85815_5526_1_914 P C) ec85815_5526_1_220 ec85815_5526_1_1106 ec85815_5526_1_1047 (ec85815_5526_1_2850 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2882 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real (ec85815_5526_1_691 P) (ec85815_5526_1_633 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1294 ec85815_5526_1_1270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2459 P C m ν (ec85815_5526_1_2520 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1294 ec85815_5526_1_1270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2882 P C m ν (ec85815_5526_1_668 P)

omit hf hc in
theorem ec85815_5526_1_2890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec85815_5526_1_1091) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2053 P C m ν (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1091 (nat_lit 10000) (ec85815_5526_1_2867 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 350) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 350) ec85815_5526_1_1078) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2057 P C m ν (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec85815_5526_1_1078 (nat_lit 350) (ec85815_5526_1_2869 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1626 ec85815_5526_1_1840) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1626 ec85815_5526_1_1840 Bool.false Bool.false (ec85815_5526_1_2864 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2902 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1613) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1613 Bool.false (nat_lit 65535) (ec85815_5526_1_2883 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec85815_5526_1_64 P))) ec85815_5526_1_1107 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_64 P) ec85815_5526_1_1107 (ec85815_5526_1_2891 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_606 P) ec85815_5526_1_1184 → @Eq.{1} Real (ec85815_5526_1_606 P) (ec85815_5526_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1103 ec85815_5526_1_1184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2052 P C m ν (ec85815_5526_1_68 P) (ec85815_5526_1_606 P) ec85815_5526_1_1103 ec85815_5526_1_1184 (ec85815_5526_1_2890 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2925 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1563 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1622 ec85815_5526_1_1563) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1622 ec85815_5526_1_1563 Bool.false Bool.false (ec85815_5526_1_2902 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2933 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec85815_5526_1_519) (Nat.mul (nat_lit 100) ec85815_5526_1_1035) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2057 P C m ν ec85815_5526_1_519 ec85815_5526_1_1035 (nat_lit 100) (ec85815_5526_1_2904 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (ec85815_5526_1_633 P) ec85815_5526_1_1286 → @Eq.{1} Real (ec85815_5526_1_633 P) (ec85815_5526_1_91 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1107 ec85815_5526_1_1286) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2052 P C m ν (ec85815_5526_1_91 P) (ec85815_5526_1_633 P) ec85815_5526_1_1107 ec85815_5526_1_1286 (ec85815_5526_1_2909 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec85815_5526_1_134) (Nat.mul (nat_lit 1048576) ec85815_5526_1_1010) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2057 P C m ν ec85815_5526_1_134 ec85815_5526_1_1010 (nat_lit 1048576) (ec85815_5526_1_2929 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2942 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec85815_5526_1_134)) (Nat.mul (nat_lit 69) ec85815_5526_1_1017) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2053 P C m ν ec85815_5526_1_134 ec85815_5526_1_1017 (nat_lit 69) (ec85815_5526_1_2928 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2956 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec85815_5526_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add (nat_lit 0) ec85815_5526_1_1010) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2060 P C m ν ec85815_5526_1_134 (nat_lit 0) ec85815_5526_1_1010 (ec85815_5526_1_2058 P C m ν) (ec85815_5526_1_2929 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add (nat_lit 0) ec85815_5526_1_1010) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2956 P C m ν OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hf hc in
theorem ec85815_5526_1_2959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_544 ec85815_5526_1_1053 → @LT.lt.{0} Real Real.instLT ec85815_5526_1_197 ec85815_5526_1_544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1030 ec85815_5526_1_1053) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2059 P C m ν ec85815_5526_1_197 ec85815_5526_1_544 ec85815_5526_1_1030 ec85815_5526_1_1053 (ec85815_5526_1_2942 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 170254828934529023)) ec85815_5526_1_1027) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1027 Bool.true (nat_lit 170254828934529023) (ec85815_5526_1_2957 P C m ν)

omit hf hc in
theorem ec85815_5526_1_2982 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1451 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1076 ec85815_5526_1_1451) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1076 ec85815_5526_1_1451 Bool.true Bool.true (ec85815_5526_1_2965 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3024 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real (ec85815_5526_1_576 P C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec85815_5526_1_189 P C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1263 ec85815_5526_1_1230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2578 P C m ν (ec85815_5526_1_2678 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1263 ec85815_5526_1_1230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3024 P C m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec85815_5526_1_145 P C) ec85815_5526_1_81 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit hf hc in
theorem ec85815_5526_1_3032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_129 m) (ec85815_5526_1_133 ν)) (Nat.add ec85815_5526_1_1221 ec85815_5526_1_1235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2656 P C m ν (ec85815_5526_1_2614 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3038 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 32767)) ec85815_5526_1_1589) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1589 Bool.false (nat_lit 32767) (ec85815_5526_1_3025 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3075 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real (ec85815_5526_1_633 P) (ec85815_5526_1_91 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1107 ec85815_5526_1_1286) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2938 P C m ν (ec85815_5526_1_2431 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1107 ec85815_5526_1_1286) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3075 P C m ν (ec85815_5526_1_1252 P)

omit hf hc in
theorem ec85815_5526_1_3082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1556) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1556 Bool.false (nat_lit 65535) (ec85815_5526_1_3078 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real (ec85815_5526_1_635 P) (ec85815_5526_1_606 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1180 ec85815_5526_1_1173) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2757 P C m ν (ec85815_5526_1_2760 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1180 ec85815_5526_1_1173) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3109 P C m ν (ec85815_5526_1_628 P)

omit hf hc in
theorem ec85815_5526_1_3118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1527) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1527 Bool.false (nat_lit 65535) (ec85815_5526_1_3110 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real (ec85815_5526_1_529 P) (ec85815_5526_1_166 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1171 ec85815_5526_1_1141) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2819 P C m ν (ec85815_5526_1_2803 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1171 ec85815_5526_1_1141) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3145 P C m ν (ec85815_5526_1_431 P)

omit hf hc in
theorem ec85815_5526_1_3149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real (ec85815_5526_1_606 P) (ec85815_5526_1_68 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1103 ec85815_5526_1_1184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2914 P C m ν (ec85815_5526_1_2732 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3151 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1103 ec85815_5526_1_1184) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3149 P C m ν (ec85815_5526_1_1041 P)

omit hf hc in
theorem ec85815_5526_1_3152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 41446434406399)) ec85815_5526_1_1519) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1519 Bool.false (nat_lit 41446434406399) (ec85815_5526_1_3146 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 65535)) ec85815_5526_1_1515) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1515 Bool.false (nat_lit 65535) (ec85815_5526_1_3151 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1531 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1522 ec85815_5526_1_1531) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1522 ec85815_5526_1_1531 Bool.false Bool.false (ec85815_5526_1_3152 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1598 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1520 ec85815_5526_1_1598) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1520 ec85815_5526_1_1598 Bool.false Bool.false (ec85815_5526_1_3160 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec85815_5526_1_2047 P C m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec85815_5526_1_914 P C) ec85815_5526_1_220) (Nat.add ec85815_5526_1_1106 ec85815_5526_1_1047) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2873 P C m ν (ec85815_5526_1_2941 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3226 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @LT.lt.{0} Real Real.instLT ec85815_5526_1_197 ec85815_5526_1_544 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1030 ec85815_5526_1_1053) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2959 P C m ν (ec85815_5526_1_2933 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3227 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1030 ec85815_5526_1_1053) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3226 P C m ν OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit hf hc in
theorem ec85815_5526_1_3230 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 2477072056319999)) ec85815_5526_1_1436) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1436 Bool.true (nat_lit 2477072056319999) (ec85815_5526_1_3227 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3250 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @Eq.{1} Real (ec85815_5526_1_467 m ν) (ec85815_5526_1_404 m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1126 ec85815_5526_1_1574) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2854 P C m ν (ec85815_5526_1_3032 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3251 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1126 ec85815_5526_1_1574) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3250 P C m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec85815_5526_1_109 m) (ec85815_5526_1_101 ν))

omit hf hc in
theorem ec85815_5526_1_3254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.mul (Nat.succ (nat_lit 32767)) ec85815_5526_1_1709) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2055 P C m ν ec85815_5526_1_1709 Bool.false (nat_lit 32767) (ec85815_5526_1_3251 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3280 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1622 ec85815_5526_1_1563) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2925 P C m ν (ec85815_5526_1_3082 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3305 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), @LT.lt.{0} Real Real.instLT (ec85815_5526_1_991 P C) (ec85815_5526_1_1069 P C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1210 ec85815_5526_1_1457) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2756 P C m ν (ec85815_5526_1_3211 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3307 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1210 ec85815_5526_1_1457) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3305 P C m ν (ec85815_5526_1_1804 P C)

omit hf hc in
theorem ec85815_5526_1_3310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1618 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1658 ec85815_5526_1_1618) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1658 ec85815_5526_1_1618 Bool.true Bool.true (ec85815_5526_1_3307 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1631 ec85815_5526_1_1714) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2822 P C m ν (ec85815_5526_1_3254 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3338 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1520 ec85815_5526_1_1598) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3169 P C m ν (ec85815_5526_1_3038 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1806 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1787 ec85815_5526_1_1806) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1787 ec85815_5526_1_1806 Bool.false Bool.false (ec85815_5526_1_3338 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1076 ec85815_5526_1_1451) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2982 P C m ν (ec85815_5526_1_3230 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1522 ec85815_5526_1_1531) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3161 P C m ν (ec85815_5526_1_3118 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1626 ec85815_5526_1_1840) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2896 P C m ν (ec85815_5526_1_3337 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) ec85815_5526_1_1899 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1889 ec85815_5526_1_1899) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_2051 P C m ν ec85815_5526_1_1889 ec85815_5526_1_1899 Bool.false Bool.false (ec85815_5526_1_3383 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1787 ec85815_5526_1_1806) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3340 P C m ν (ec85815_5526_1_3280 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1658 ec85815_5526_1_1618) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3310 P C m ν (ec85815_5526_1_3343 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec85815_5526_1_2047 P C m ν) (Nat.add ec85815_5526_1_1889 ec85815_5526_1_1899) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (m ν : Nat) ↦ ec85815_5526_1_3386 P C m ν (ec85815_5526_1_3410 P C m ν)

omit hf hc in
theorem ec85815_5526_1_3467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_3464 P C i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C))) ↦ ec85815_5526_1_949 P C (ec85815_5526_1_3464 P C i) (ec85815_5526_1_1764 P C) (ec85815_5526_1_3466 P C i h)

omit hf hc in
theorem ec85815_5526_1_3468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P), Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec85815_5526_1_3460 P i) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (C : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Setup P) (i : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (h : Not (@LE.le.{0} Real Real.instLE (ec85815_5526_1_528 P C i) (ec85815_5526_1_914 P C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec85815_5526_1_3460 P i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec85815_5526_1_3460 P i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec85815_5526_1_3464 P C i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec85815_5526_1_504 P C i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec85815_5526_1_88 P C)).1) (ec85815_5526_1_3467 P C i h))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Scale.instNeZeroNatN_1 _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

lemma shift_star (t : ℤ) : shift t P.star = t := ite_eq_left rfl

@[reducible] noncomputable def ec82752_1634_1_554 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec82752_1634_1_543

theorem ec82752_1634_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec82752_1634_1_547 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec82752_1634_1_547 P))) (ec82752_1634_1_547 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec82752_1634_1_547 P)

@[reducible] noncomputable def ec82752_1634_1_652 :
    Nat :=
  ec82752_1634_1_554 ec82752_1634_1_96

theorem ec82752_1634_1_1917 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) {β : Type} {a₁ a₂ : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)} (f : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i) → β), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) a₁ a₂ → @Eq.{1} β (f a₁) (f a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i))

theorem ec82752_1634_1_1918 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) {β : Type} {f₁ f₂ : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i) → β} {a₁ a₂ : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)}, @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i) → β) f₁ f₂ → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) a₁ a₂ → @Eq.{1} β (f₁ a₁) (f₂ a₂) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) ↦ @congr.{1, 1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i))

theorem ec82752_1634_1_1919 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) {a b c : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)}, @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) a b → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) b c → @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i)) a c :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (i : Fin (ec82752_1634_1_4 P)) ↦ @Eq.trans.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (ec82752_1634_1_1884 P i)) (ec82752_1634_1_1895 P i))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end


