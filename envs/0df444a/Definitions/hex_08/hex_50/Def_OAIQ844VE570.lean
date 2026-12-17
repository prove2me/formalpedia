-- Prove2me | Definitions.hex_08.hex_50.Def_OAIQ844VE570
-- name    : OAIQ844VE570
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:35:43.917889+00:00
-- url     : https://prove2.me/theorems/0850c7c6-dbfc-54d9-8993-0512c3a9f2c4
-- title:
--   Definitions bundle OAIQ844VE570 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 443 declarations of OpenAI's Lean: 201 definitions and 242 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1003`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1080`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1084`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1088`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1089`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1109`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1110`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1126`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1136`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1137`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1147`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1161`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1166`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1186`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1196`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1200`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1204`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1205`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1210`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1215`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1222`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1233`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1245`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1249`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1256`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1264`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1269`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1285`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1293`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1299`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1313`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1314`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1315`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1319`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1324`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1330`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec47247_6126_1_1334` and 161 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_CongruenceCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruenceCorrection.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE563`, `OAIQ844VE564` and `OAIQ844VE565` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE577`.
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
import Definitions.hex_b4.hex_c8.Def_OAIQ844VE563
import Definitions.hex_4d.hex_49.Def_OAIQ844VE564
import Definitions.hex_f2.hex_87.Def_OAIQ844VE565

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CongruenceCorrection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence correction on a padded list

For small masks `x` and `y` congruent modulo `ℓ^s`, we transport each
`g * x` to `g * y` as `g` ranges over the repeated box. The matrix reduces
to the identity modulo `ℓ^b`.

Write `x⁻¹ * y` as a bounded word in elementary shifts divisible by `ℓ`,
using `ABC.Effective.Fold.Tiny.word`. Correct each shift by Hermite
interpolation and conjugate the correction by the permutation matching
the node offsets. Conjugation preserves the identity reduction. Applying
it again when composing the corrections avoids bounding prefixes of the word.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom alphabet)
open OAI.NumberTheory.ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open BoxAux

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} {C : Setup P}

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {L : ℝ} (hL : span P 300 ≤ L) (A : SamplingPattern C (exp (-P.X / 5)))
include hL

omit hL in
@[reducible] noncomputable def ec47247_6126_1_511 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_435

omit hL in
@[reducible] noncomputable def ec47247_6126_1_530 :
    Nat :=
  ec47247_6126_1_511 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_606 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_530

omit hL in
@[reducible] noncomputable def ec47247_6126_1_612 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_530

omit hL in
@[reducible] noncomputable def ec47247_6126_1_623 :
    Nat :=
  ec47247_6126_1_511 ec47247_6126_1_62

omit hL in
@[reducible] noncomputable def ec47247_6126_1_676 :
    Nat :=
  ec47247_6126_1_511 ec47247_6126_1_133

omit hL in
@[reducible] noncomputable def ec47247_6126_1_692 :
    Nat :=
  ec47247_6126_1_74 ec47247_6126_1_606

omit hL in
@[reducible] noncomputable def ec47247_6126_1_713 :
    Nat :=
  ec47247_6126_1_511 ec47247_6126_1_241

omit hL in
@[reducible] noncomputable def ec47247_6126_1_757 :
    Nat :=
  ec47247_6126_1_511 ec47247_6126_1_362

omit hL in
@[reducible] noncomputable def ec47247_6126_1_812 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_788

omit hL in
@[reducible] noncomputable def ec47247_6126_1_977 :
    Nat :=
  ec47247_6126_1_812 ec47247_6126_1_199

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1003 :
    Nat :=
  Nat.add ec47247_6126_1_623 ec47247_6126_1_676

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1080 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1084 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1088 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1089 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1100 :
    Nat :=
  ec47247_6126_1_1088 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1109 :
    Nat :=
  ec47247_6126_1_1089 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1110 :
    Nat :=
  ec47247_6126_1_1084 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1126 :
    Nat :=
  ec47247_6126_1_1080 (nat_lit 1)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1136 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_64

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1137 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_64

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1147 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_52

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1161 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_52

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1166 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_6126_1_1126

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1186 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_114

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1196 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_6126_1_1147

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1200 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1137

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1204 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_1136

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1205 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1161

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1210 :
    Nat :=
  Nat.add (nat_lit 0) ec47247_6126_1_1147

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1215 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_142

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1217 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_142

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1221 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec47247_6126_1_1136

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1222 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_114

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1233 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_222

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1245 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_202

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1249 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_202

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1256 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_222

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1264 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3488959915389373054128313335807)) ec47247_6126_1_1204

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1269 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11629866384692732660672364543)) ec47247_6126_1_1210

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1285 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_1249

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1293 :
    Nat :=
  Nat.mul (nat_lit 2) ec47247_6126_1_1245

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1299 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_306

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1313 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_368

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1314 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_368

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1315 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_306

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1319 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_1233

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1324 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_423

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1330 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_472

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1334 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_472

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1340 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_423

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1369 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_519

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1371 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_519

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1380 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_567

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1390 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_567

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1406 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_626

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1409 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_637

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1410 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_637

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1414 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_626

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1426 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_669

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1431 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_1414

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1432 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_655

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1438 :
    Nat :=
  Nat.mul (nat_lit 380) ec47247_6126_1_1410

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1442 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_655

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1446 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_669

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1449 :
    Nat :=
  Nat.mul (nat_lit 10000) ec47247_6126_1_1409

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1465 :
    Nat :=
  Nat.mul (nat_lit 10000) ec47247_6126_1_1432

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1467 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_719

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1476 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_721

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1478 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_719

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1481 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_721

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1488 :
    Nat :=
  Nat.mul (nat_lit 380) ec47247_6126_1_1442

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1517 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_742

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1527 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_758

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1531 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_758

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1537 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_742

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1573 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_777

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1581 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_789

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1582 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_777

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1590 :
    Nat :=
  Nat.mul (nat_lit 65536) ec47247_6126_1_1527

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1591 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_789

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1604 :
    Nat :=
  Nat.mul (nat_lit 300) ec47247_6126_1_1582

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1607 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_837

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1612 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_837

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1613 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_850

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1617 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_850

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1625 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_868

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1627 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_871

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1635 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_868

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1637 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_871

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1653 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_912

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1656 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_913

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1658 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_912

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1660 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_913

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1673 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_954

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1674 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_969

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1678 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_969

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1680 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_954

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1692 :
    Nat :=
  ec47247_6126_1_1089 ec47247_6126_1_1019

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1693 :
    Nat :=
  ec47247_6126_1_1088 ec47247_6126_1_1019

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1695 :
    Nat :=
  ec47247_6126_1_1080 ec47247_6126_1_1017

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1696 :
    Nat :=
  ec47247_6126_1_1084 ec47247_6126_1_1017

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1697 :
    Nat :=
  Nat.mul (nat_lit 4) ec47247_6126_1_1680

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1798 :
    Nat :=
  Nat.add ec47247_6126_1_1299 ec47247_6126_1_1100

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1823 :
    Nat :=
  Nat.add ec47247_6126_1_1313 ec47247_6126_1_1215

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1832 :
    Nat :=
  Nat.add ec47247_6126_1_1340 ec47247_6126_1_1186

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1840 :
    Nat :=
  ec47247_6126_1_63 ec47247_6126_1_1823

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1850 :
    Nat :=
  Nat.add ec47247_6126_1_1390 ec47247_6126_1_1221

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1853 :
    Nat :=
  Nat.add ec47247_6126_1_1200 ec47247_6126_1_1390

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1859 :
    Nat :=
  Nat.add ec47247_6126_1_1205 ec47247_6126_1_1369

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1864 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_1832

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1880 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 189136895998)) ec47247_6126_1_1853

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1882 :
    Nat :=
  ec47247_6126_1_59 ec47247_6126_1_1859

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1918 :
    Nat :=
  Nat.add ec47247_6126_1_1334 ec47247_6126_1_1406

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1919 :
    Nat :=
  Nat.add ec47247_6126_1_1446 ec47247_6126_1_1285

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1928 :
    Nat :=
  Nat.add ec47247_6126_1_1488 ec47247_6126_1_1314

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1929 :
    Nat :=
  Nat.add ec47247_6126_1_1380 ec47247_6126_1_1410

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1930 :
    Nat :=
  Nat.add ec47247_6126_1_1438 ec47247_6126_1_1324

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1931 :
    Nat :=
  Nat.add ec47247_6126_1_1481 ec47247_6126_1_1293

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1950 :
    Nat :=
  Nat.add ec47247_6126_1_1371 ec47247_6126_1_1442

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1952 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 189136895999)) ec47247_6126_1_1929

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1953 :
    Nat :=
  ec47247_6126_1_63 ec47247_6126_1_1928

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1954 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_1930

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1960 :
    Nat :=
  Nat.add ec47247_6126_1_1217 ec47247_6126_1_1635

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1962 :
    Nat :=
  ec47247_6126_1_59 ec47247_6126_1_1950

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1980 :
    Nat :=
  Nat.add ec47247_6126_1_1673 ec47247_6126_1_1196

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1981 :
    Nat :=
  Nat.add ec47247_6126_1_1431 ec47247_6126_1_1478

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1991 :
    Nat :=
  Nat.add ec47247_6126_1_1222 ec47247_6126_1_1674

omit hL in
@[reducible] noncomputable def ec47247_6126_1_1997 :
    Nat :=
  Nat.add ec47247_6126_1_1319 ec47247_6126_1_1653

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2005 :
    Nat :=
  Nat.add ec47247_6126_1_1467 ec47247_6126_1_1537

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2007 :
    Nat :=
  Nat.add ec47247_6126_1_1256 ec47247_6126_1_1696

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2012 :
    Nat :=
  Nat.add ec47247_6126_1_1315 ec47247_6126_1_1692

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2018 :
    Nat :=
  ec47247_6126_1_23 ec47247_6126_1_2005

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2019 :
    Nat :=
  Nat.add ec47247_6126_1_1465 ec47247_6126_1_1607

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2021 :
    Nat :=
  Nat.add ec47247_6126_1_1449 ec47247_6126_1_1637

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2034 :
    Nat :=
  Nat.add ec47247_6126_1_1604 ec47247_6126_1_1531

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2039 :
    Nat :=
  ec47247_6126_1_63 ec47247_6126_1_2019

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2040 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2021

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2050 :
    Nat :=
  Nat.add ec47247_6126_1_1612 ec47247_6126_1_1581

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2051 :
    Nat :=
  ec47247_6126_1_63 ec47247_6126_1_2034

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2055 :
    Nat :=
  Nat.add ec47247_6126_1_1591 ec47247_6126_1_1625

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2060 :
    Nat :=
  ec47247_6126_1_63 ec47247_6126_1_2050

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2065 :
    Nat :=
  Nat.add ec47247_6126_1_1697 ec47247_6126_1_1478

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2070 :
    Nat :=
  Nat.add ec47247_6126_1_1627 ec47247_6126_1_1613

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2076 :
    Nat :=
  ec47247_6126_1_63 ec47247_6126_1_2055

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2086 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2070

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2089 :
    Nat :=
  Nat.add ec47247_6126_1_1617 ec47247_6126_1_1678

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2091 :
    Nat :=
  Nat.add ec47247_6126_1_1693 ec47247_6126_1_1573

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2102 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2091

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2103 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2089

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2105 :
    Nat :=
  Nat.add ec47247_6126_1_1653 ec47247_6126_1_1673

omit hL in
theorem ec47247_6126_1_2111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec47247_6126_1_986 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec47247_6126_1_1093 P).1 (ec47247_6126_1_985 P).1 (ec47247_6126_1_1672 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2119 :
    Nat :=
  Nat.add ec47247_6126_1_1798 ec47247_6126_1_1476

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2127 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2119

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2128 :
    Nat :=
  Nat.add ec47247_6126_1_1960 ec47247_6126_1_1110

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2137 :
    Nat :=
  ec47247_6126_1_63 ec47247_6126_1_2128

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2138 :
    Nat :=
  Nat.add ec47247_6126_1_1991 ec47247_6126_1_1109

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2141 :
    Nat :=
  Nat.add ec47247_6126_1_1166 ec47247_6126_1_1980

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2147 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2138

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2149 :
    Nat :=
  Nat.add ec47247_6126_1_1590 ec47247_6126_1_1850

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2171 :
    Nat :=
  Nat.add ec47247_6126_1_1660 ec47247_6126_1_1919

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2175 :
    Nat :=
  Nat.add ec47247_6126_1_1931 ec47247_6126_1_1656

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2179 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2171

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2181 :
    Nat :=
  Nat.add ec47247_6126_1_1695 ec47247_6126_1_1918

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2185 :
    Nat :=
  Nat.add ec47247_6126_1_1426 ec47247_6126_1_2012

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2186 :
    Nat :=
  Nat.add ec47247_6126_1_2065 ec47247_6126_1_1269

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2188 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2175

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2194 :
    Nat :=
  ec47247_6126_1_70 ec47247_6126_1_2185

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2195 :
    Nat :=
  ec47247_6126_1_69 ec47247_6126_1_2181

omit hL in
theorem ec47247_6126_1_2215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1197 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec47247_6126_1_1197 P) (ec47247_6126_1_2111 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2218 :
    Nat :=
  Nat.add ec47247_6126_1_1658 ec47247_6126_1_2007

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2222 :
    Nat :=
  ec47247_6126_1_69 ec47247_6126_1_2218

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2238 :
    Nat :=
  Nat.add ec47247_6126_1_1517 ec47247_6126_1_2105

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2245 :
    Nat :=
  ec47247_6126_1_23 ec47247_6126_1_2238

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2246 :
    Nat :=
  Nat.add ec47247_6126_1_1840 ec47247_6126_1_1953

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2250 :
    Nat :=
  Nat.add ec47247_6126_1_1864 ec47247_6126_1_1954

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2278 :
    Nat :=
  Nat.add ec47247_6126_1_2188 ec47247_6126_1_1264

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2288 :
    Nat :=
  Nat.add ec47247_6126_1_1981 ec47247_6126_1_1997

omit hL in
theorem ec47247_6126_1_2290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec47247_6126_1_1197 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1197 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec47247_6126_1_1197 P)).2.1 (ec47247_6126_1_2215 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2292 :
    Nat :=
  Nat.add ec47247_6126_1_1962 ec47247_6126_1_2018

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2296 :
    Nat :=
  Nat.add ec47247_6126_1_1952 ec47247_6126_1_2051

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2322 :
    Nat :=
  Nat.add ec47247_6126_1_2086 ec47247_6126_1_2040

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2335 :
    Nat :=
  Nat.add ec47247_6126_1_1880 ec47247_6126_1_2194

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2345 :
    Nat :=
  Nat.add ec47247_6126_1_2102 ec47247_6126_1_2147

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2346 :
    Nat :=
  Nat.add ec47247_6126_1_2103 ec47247_6126_1_2149

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2365 :
    Nat :=
  Nat.add ec47247_6126_1_2137 ec47247_6126_1_2141

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2366 :
    Nat :=
  Nat.add ec47247_6126_1_2195 ec47247_6126_1_2076

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2369 :
    Nat :=
  Nat.add ec47247_6126_1_2039 ec47247_6126_1_2222

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2389 :
    Nat :=
  Nat.add ec47247_6126_1_2179 ec47247_6126_1_2127

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2393 :
    Nat :=
  Nat.add ec47247_6126_1_1882 ec47247_6126_1_2288

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2396 :
    Nat :=
  Nat.add ec47247_6126_1_2060 ec47247_6126_1_2245

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2452 :
    Nat :=
  Nat.add ec47247_6126_1_2186 ec47247_6126_1_2292

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2488 :
    Nat :=
  Nat.add ec47247_6126_1_2278 ec47247_6126_1_2296

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2491 :
    Nat :=
  Nat.add ec47247_6126_1_2322 ec47247_6126_1_2250

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2513 :
    Nat :=
  Nat.add ec47247_6126_1_2246 ec47247_6126_1_2366

omit hL in
theorem ec47247_6126_1_2532 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P) ec47247_6126_1_24 ec47247_6126_1_453 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1878 P ec47247_6126_1_24 ec47247_6126_1_266 ec47247_6126_1_453 (ec47247_6126_1_2463 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2542 :
    Nat :=
  Nat.add ec47247_6126_1_2346 ec47247_6126_1_2345

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2545 :
    Nat :=
  Nat.add ec47247_6126_1_2335 ec47247_6126_1_2389

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2549 :
    Nat :=
  Nat.add ec47247_6126_1_2365 ec47247_6126_1_2393

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2555 :
    Nat :=
  Nat.add ec47247_6126_1_2396 ec47247_6126_1_2369

omit hL in
theorem ec47247_6126_1_2559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10725960) ec47247_6126_1_360 (ec47247_6126_1_1804 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_360 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_1883 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10725960)) (ec47247_6126_1_2532 P)

omit hL in
theorem ec47247_6126_1_2614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13955839661557492218057338388480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13955839661557492218057338388480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)

omit hL in
theorem ec47247_6126_1_2615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13955839661557492218057338388480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13955839661557492218057338388480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)

omit hL in
theorem ec47247_6126_1_2616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)

omit hL in
theorem ec47247_6126_1_2617 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13955839661557492218057338388480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13955839661557492218057338388480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13955839661557492218057338388480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)

omit hL in
theorem ec47247_6126_1_2619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2618 P)

omit hL in
theorem ec47247_6126_1_2620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2618 P)

omit hL in
theorem ec47247_6126_1_2621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec47247_6126_1_2618 P)

omit hL in
theorem ec47247_6126_1_2622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2618 P)

omit hL in
theorem ec47247_6126_1_2623 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2618 P)

omit hL in
theorem ec47247_6126_1_2624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2618 P)

omit hL in
theorem ec47247_6126_1_2625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2618 P)

omit hL in
theorem ec47247_6126_1_2626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2618 P)

omit hL in
theorem ec47247_6126_1_2627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2618 P)

omit hL in
theorem ec47247_6126_1_2629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P)

omit hL in
theorem ec47247_6126_1_2630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_435 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P)

omit hL in
theorem ec47247_6126_1_2631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_435 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P)

omit hL in
theorem ec47247_6126_1_2632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P) ec47247_6126_1_435 (ec47247_6126_1_2611 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P)

omit hL in
theorem ec47247_6126_1_2633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2628 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2628 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2628 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2628 P)

omit hL in
theorem ec47247_6126_1_2634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2628 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2628 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2628 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2628 P)

omit hL in
theorem ec47247_6126_1_2635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2628 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2628 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2628 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2628 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2662 :
    Nat :=
  Nat.add ec47247_6126_1_2488 ec47247_6126_1_2491

omit hL in
theorem ec47247_6126_1_2663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) ec47247_6126_1_604 (ec47247_6126_1_2333 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2373 P ec47247_6126_1_604 (ec47247_6126_1_111 P) (ec47247_6126_1_2333 P) (ec47247_6126_1_2372 P)

omit hL in
theorem ec47247_6126_1_2672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)

omit hL in
theorem ec47247_6126_1_2673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)

omit hL in
theorem ec47247_6126_1_2674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)

omit hL in
theorem ec47247_6126_1_2676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46519465538770930647838490744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46519465538770930647838490744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46519465538770930647838490744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)

omit hL in
theorem ec47247_6126_1_2677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2675 P)

omit hL in
theorem ec47247_6126_1_2678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec47247_6126_1_2675 P)

omit hL in
theorem ec47247_6126_1_2679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec47247_6126_1_2675 P)

omit hL in
theorem ec47247_6126_1_2680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec47247_6126_1_2675 P)

omit hL in
theorem ec47247_6126_1_2681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec47247_6126_1_2675 P)

omit hL in
theorem ec47247_6126_1_2682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec47247_6126_1_2675 P)

omit hL in
theorem ec47247_6126_1_2683 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec47247_6126_1_2675 P)

omit hL in
theorem ec47247_6126_1_2684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec47247_6126_1_2675 P)

omit hL in
theorem ec47247_6126_1_2685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec47247_6126_1_2675 P)

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2687 :
    Nat :=
  Nat.add ec47247_6126_1_2452 ec47247_6126_1_2555

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2705 :
    Nat :=
  Nat.add ec47247_6126_1_2513 ec47247_6126_1_2549

omit hL in
@[reducible] noncomputable def ec47247_6126_1_2707 :
    Nat :=
  Nat.add ec47247_6126_1_2542 ec47247_6126_1_2545

omit hL in
theorem ec47247_6126_1_2754 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1043 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_659 ec47247_6126_1_584) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2371 P ec47247_6126_1_584 (ec47247_6126_1_1043 P) (ec47247_6126_1_2275 P) (ec47247_6126_1_2663 P)

omit hL in
theorem ec47247_6126_1_2755 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) ec47247_6126_1_584 (ec47247_6126_1_2275 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2373 P ec47247_6126_1_584 (ec47247_6126_1_1043 P) (ec47247_6126_1_2275 P) (ec47247_6126_1_2663 P)

omit hL in
theorem ec47247_6126_1_2763 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) ec47247_6126_1_407 (ec47247_6126_1_2214 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2373 P ec47247_6126_1_407 (ec47247_6126_1_806 P) (ec47247_6126_1_2214 P) (ec47247_6126_1_2755 P)

omit hL in
theorem ec47247_6126_1_2774 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_1019 (ec47247_6126_1_2566 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_1019 (ec47247_6126_1_235 P) (ec47247_6126_1_2566 P) (ec47247_6126_1_2616 P)

omit hL in
theorem ec47247_6126_1_2776 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P) ec47247_6126_1_362 (ec47247_6126_1_2458 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2629 P ec47247_6126_1_362 (ec47247_6126_1_2394 P) (ec47247_6126_1_2458 P) (ec47247_6126_1_2632 P)

omit hL in
theorem ec47247_6126_1_2779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) ec47247_6126_1_299 (ec47247_6126_1_2100 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2373 P ec47247_6126_1_299 (ec47247_6126_1_1090 P) (ec47247_6126_1_2100 P) (ec47247_6126_1_2763 P)

omit hL in
theorem ec47247_6126_1_2784 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) ec47247_6126_1_244 (ec47247_6126_1_1908 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2373 P ec47247_6126_1_244 (ec47247_6126_1_835 P) (ec47247_6126_1_1908 P) (ec47247_6126_1_2779 P)

omit hL in
theorem ec47247_6126_1_2785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_1017 (ec47247_6126_1_2659 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_1017 (ec47247_6126_1_1668 P) (ec47247_6126_1_2659 P) (ec47247_6126_1_2672 P)

omit hL in
theorem ec47247_6126_1_2791 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) ec47247_6126_1_115 ec47247_6126_1_1101 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2373 P ec47247_6126_1_115 (ec47247_6126_1_1430 P) ec47247_6126_1_1101 (ec47247_6126_1_2784 P)

omit hL in
theorem ec47247_6126_1_2792 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P) ec47247_6126_1_241 (ec47247_6126_1_2447 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2629 P ec47247_6126_1_241 (ec47247_6126_1_798 P) (ec47247_6126_1_2447 P) (ec47247_6126_1_2776 P)

omit hL in
theorem ec47247_6126_1_2796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_969 (ec47247_6126_1_2557 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_969 (ec47247_6126_1_98 P) (ec47247_6126_1_2557 P) (ec47247_6126_1_2774 P)

omit hL in
theorem ec47247_6126_1_2798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) ec47247_6126_1_79 ec47247_6126_1_447 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2373 P ec47247_6126_1_79 ec47247_6126_1_739 ec47247_6126_1_447 (ec47247_6126_1_2791 P)

omit hL in
theorem ec47247_6126_1_2801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_659 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2374 P (nat_lit 1) ec47247_6126_1_177 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5534023222112865487500)) (ec47247_6126_1_2798 P)

omit hL in
theorem ec47247_6126_1_2814 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P) ec47247_6126_1_133 (ec47247_6126_1_2361 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2629 P ec47247_6126_1_133 (ec47247_6126_1_1756 P) (ec47247_6126_1_2361 P) (ec47247_6126_1_2792 P)

omit hL in
theorem ec47247_6126_1_2816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_954 (ec47247_6126_1_2650 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_954 (ec47247_6126_1_1197 P) (ec47247_6126_1_2650 P) (ec47247_6126_1_2785 P)

omit hL in
theorem ec47247_6126_1_2817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_1197 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_954) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_954 (ec47247_6126_1_1197 P) (ec47247_6126_1_2650 P) (ec47247_6126_1_2785 P)

omit hL in
theorem ec47247_6126_1_2822 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_913 (ec47247_6126_1_2538 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_913 (ec47247_6126_1_1237 P) (ec47247_6126_1_2538 P) (ec47247_6126_1_2796 P)

omit hL in
theorem ec47247_6126_1_2829 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P) ec47247_6126_1_62 (ec47247_6126_1_1500 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2629 P ec47247_6126_1_62 (ec47247_6126_1_2303 P) (ec47247_6126_1_1500 P) (ec47247_6126_1_2814 P)

omit hL in
theorem ec47247_6126_1_2834 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_871 (ec47247_6126_1_2514 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_871 (ec47247_6126_1_893 P) (ec47247_6126_1_2514 P) (ec47247_6126_1_2822 P)

omit hL in
theorem ec47247_6126_1_2836 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec47247_6126_1_435 (ec47247_6126_1_2611 P)) (ec47247_6126_1_1413 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_435 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2630 P (nat_lit 1) (ec47247_6126_1_1413 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec47247_6126_1_2829 P)

omit hL in
theorem ec47247_6126_1_2839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_1768 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_912) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_912 (ec47247_6126_1_1768 P) (ec47247_6126_1_2570 P) (ec47247_6126_1_2816 P)

omit hL in
theorem ec47247_6126_1_2840 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_912 (ec47247_6126_1_2570 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_912 (ec47247_6126_1_1768 P) (ec47247_6126_1_2570 P) (ec47247_6126_1_2816 P)

omit hL in
theorem ec47247_6126_1_2848 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_850 (ec47247_6126_1_2473 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_850 (ec47247_6126_1_956 P) (ec47247_6126_1_2473 P) (ec47247_6126_1_2834 P)

omit hL in
theorem ec47247_6126_1_2853 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_868 (ec47247_6126_1_2561 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_868 (ec47247_6126_1_98 P) (ec47247_6126_1_2561 P) (ec47247_6126_1_2840 P)

omit hL in
theorem ec47247_6126_1_2856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_777 (ec47247_6126_1_2457 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_777 (ec47247_6126_1_126 P) (ec47247_6126_1_2457 P) (ec47247_6126_1_2848 P)

omit hL in
theorem ec47247_6126_1_2865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_837 (ec47247_6126_1_2546 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_837 (ec47247_6126_1_893 P) (ec47247_6126_1_2546 P) (ec47247_6126_1_2853 P)

omit hL in
theorem ec47247_6126_1_2866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_758 (ec47247_6126_1_2438 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_758 (ec47247_6126_1_770 P) (ec47247_6126_1_2438 P) (ec47247_6126_1_2856 P)

omit hL in
theorem ec47247_6126_1_2876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_1561 ec47247_6126_1_1688) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2379 P ec47247_6126_1_1561 ec47247_6126_1_1688 Bool.false Bool.false (ec47247_6126_1_2377 P ec47247_6126_1_1487 Bool.false (nat_lit 49) (ec47247_6126_1_2375 P (ec47247_6126_1_806 P) (ec47247_6126_1_835 P) ec47247_6126_1_915 ec47247_6126_1_845 (ec47247_6126_1_2371 P ec47247_6126_1_407 (ec47247_6126_1_806 P) (ec47247_6126_1_2214 P) (ec47247_6126_1_2755 P)) (ec47247_6126_1_2374 P ec47247_6126_1_244 (ec47247_6126_1_835 P) (ec47247_6126_1_1908 P) (ec47247_6126_1_2779 P)) (ec47247_6126_1_809 P))) (ec47247_6126_1_2377 P ec47247_6126_1_1652 Bool.false (nat_lit 24) (ec47247_6126_1_2375 P (ec47247_6126_1_111 P) (ec47247_6126_1_841 P) ec47247_6126_1_1022 ec47247_6126_1_961 (ec47247_6126_1_2371 P ec47247_6126_1_604 (ec47247_6126_1_111 P) (ec47247_6126_1_2333 P) (ec47247_6126_1_2372 P)) (ec47247_6126_1_2381 P (ec47247_6126_1_806 P) ec47247_6126_1_918 (nat_lit 2) (ec47247_6126_1_2374 P ec47247_6126_1_407 (ec47247_6126_1_806 P) (ec47247_6126_1_2214 P) (ec47247_6126_1_2755 P))) (ec47247_6126_1_1665 P)))

omit hL in
theorem ec47247_6126_1_2885 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_770 P) ec47247_6126_1_1531 → @Eq.{1} Real (ec47247_6126_1_770 P) (ec47247_6126_1_247 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1604 ec47247_6126_1_1531) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2623 P (ec47247_6126_1_247 P) (ec47247_6126_1_770 P) ec47247_6126_1_1604 ec47247_6126_1_1531 (ec47247_6126_1_2622 P (ec47247_6126_1_126 P) ec47247_6126_1_1582 (nat_lit 300) (ec47247_6126_1_2615 P ec47247_6126_1_777 (ec47247_6126_1_126 P) (ec47247_6126_1_2457 P) (ec47247_6126_1_2848 P)))

omit hL in
theorem ec47247_6126_1_2909 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (ec47247_6126_1_1511 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 ec47247_6126_1_721) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P ec47247_6126_1_721 (ec47247_6126_1_1511 P) (ec47247_6126_1_2349 P) (ec47247_6126_1_2866 P)

omit hL in
theorem ec47247_6126_1_2910 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_721 (ec47247_6126_1_2349 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_721 (ec47247_6126_1_1511 P) (ec47247_6126_1_2349 P) (ec47247_6126_1_2866 P)

omit hL in
theorem ec47247_6126_1_2911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1511 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 ec47247_6126_1_721) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P ec47247_6126_1_721 (ec47247_6126_1_1511 P) (ec47247_6126_1_2349 P) (ec47247_6126_1_2866 P)

omit hL in
theorem ec47247_6126_1_2913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_956 P) ec47247_6126_1_1581 → @Eq.{1} Real (ec47247_6126_1_956 P) (ec47247_6126_1_893 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1612 ec47247_6126_1_1581) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2681 P (ec47247_6126_1_893 P) (ec47247_6126_1_956 P) ec47247_6126_1_1612 ec47247_6126_1_1581 (ec47247_6126_1_2676 P ec47247_6126_1_837 (ec47247_6126_1_893 P) (ec47247_6126_1_2546 P) (ec47247_6126_1_2853 P))

omit hL in
theorem ec47247_6126_1_2924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2628 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_2303 P) (ec47247_6126_1_1756 P)) (Nat.add ec47247_6126_1_623 ec47247_6126_1_676) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2628 P) (ec47247_6126_1_2303 P) (ec47247_6126_1_1756 P) ec47247_6126_1_623 ec47247_6126_1_676 (ec47247_6126_1_2630 P ec47247_6126_1_62 (ec47247_6126_1_2303 P) (ec47247_6126_1_1500 P) (ec47247_6126_1_2814 P)) (ec47247_6126_1_2630 P ec47247_6126_1_133 (ec47247_6126_1_1756 P) (ec47247_6126_1_2361 P) (ec47247_6126_1_2792 P))

omit hL in
theorem ec47247_6126_1_2938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_789 (ec47247_6126_1_2530 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_789 (ec47247_6126_1_956 P) (ec47247_6126_1_2530 P) (ec47247_6126_1_2865 P)

omit hL in
theorem ec47247_6126_1_2940 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_956 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_789) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_789 (ec47247_6126_1_956 P) (ec47247_6126_1_2530 P) (ec47247_6126_1_2865 P)

omit hL in
theorem ec47247_6126_1_2945 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5534023222112865487500) ec47247_6126_1_659 (Nat.add (Nat.add ec47247_6126_1_2252 ec47247_6126_1_2319) (Nat.mul (Nat.succ n) (Nat.add (ec47247_6126_1_689 ec47247_6126_1_244) (Nat.add ec47247_6126_1_772 ec47247_6126_1_804))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)) (Nat.add ec47247_6126_1_2252 ec47247_6126_1_2319) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1759 P) (ec47247_6126_1_835 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P) (Nat.add ec47247_6126_1_2252 ec47247_6126_1_2319) (ec47247_6126_1_1759 P) (ec47247_6126_1_835 P) (Nat.add ec47247_6126_1_772 ec47247_6126_1_804) (ec47247_6126_1_689 ec47247_6126_1_244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec47247_6126_1_2370 P) (ec47247_6126_1_1430 P) ec47247_6126_1_800 ec47247_6126_1_772 ec47247_6126_1_804 (ec47247_6126_1_2374 P ec47247_6126_1_115 (ec47247_6126_1_1430 P) ec47247_6126_1_1101 (ec47247_6126_1_2784 P)) (ec47247_6126_1_2381 P ec47247_6126_1_739 ec47247_6126_1_744 (nat_lit 2) (ec47247_6126_1_2374 P ec47247_6126_1_79 ec47247_6126_1_739 ec47247_6126_1_447 (ec47247_6126_1_2791 P)))) (ec47247_6126_1_2371 P ec47247_6126_1_244 (ec47247_6126_1_835 P) (ec47247_6126_1_1908 P) (ec47247_6126_1_2779 P))

omit hL in
theorem ec47247_6126_1_2946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5534023222112865487500) ec47247_6126_1_659 (Nat.add (Nat.add ec47247_6126_1_2252 ec47247_6126_1_2319) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec47247_6126_1_689 ec47247_6126_1_244) (Nat.add ec47247_6126_1_772 ec47247_6126_1_804))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)) (Nat.add ec47247_6126_1_2252 ec47247_6126_1_2319) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1759 P) (ec47247_6126_1_835 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2945 P (nat_lit 49)

omit hL in
theorem ec47247_6126_1_2947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5534023222112865487500) ec47247_6126_1_659 (ec47247_6126_1_2347 P)) (Nat.add ec47247_6126_1_2252 ec47247_6126_1_2319) Bool.true → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1759 P) (ec47247_6126_1_835 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2946 P (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_2957 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_800) ec47247_6126_1_1293 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1511 P) ec47247_6126_1_800)) (Nat.add ec47247_6126_1_1481 ec47247_6126_1_1293) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2621 P (ec47247_6126_1_1511 P) ec47247_6126_1_800 ec47247_6126_1_1481 ec47247_6126_1_1293 (ec47247_6126_1_2911 P)

omit hL in
theorem ec47247_6126_1_2961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (ec47247_6126_1_727 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 ec47247_6126_1_669) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P ec47247_6126_1_669 (ec47247_6126_1_727 P) (ec47247_6126_1_2318 P) (ec47247_6126_1_2910 P)

omit hL in
theorem ec47247_6126_1_2962 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_669 (ec47247_6126_1_2318 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_669 (ec47247_6126_1_727 P) (ec47247_6126_1_2318 P) (ec47247_6126_1_2910 P)

omit hL in
theorem ec47247_6126_1_2963 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_727 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 ec47247_6126_1_669) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P ec47247_6126_1_669 (ec47247_6126_1_727 P) (ec47247_6126_1_2318 P) (ec47247_6126_1_2910 P)

omit hL in
theorem ec47247_6126_1_2970 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_1508 ec47247_6126_1_1618) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2379 P ec47247_6126_1_1508 ec47247_6126_1_1618 Bool.false Bool.false (ec47247_6126_1_2377 P ec47247_6126_1_1453 Bool.false (nat_lit 49) (ec47247_6126_1_2378 P (ec47247_6126_1_1430 P) (ec47247_6126_1_1133 P) ec47247_6126_1_776 ec47247_6126_1_933 (ec47247_6126_1_2371 P ec47247_6126_1_115 (ec47247_6126_1_1430 P) ec47247_6126_1_1101 (ec47247_6126_1_2784 P)) (ec47247_6126_1_2381 P (ec47247_6126_1_1090 P) ec47247_6126_1_879 (nat_lit 4) (ec47247_6126_1_2374 P ec47247_6126_1_299 (ec47247_6126_1_1090 P) (ec47247_6126_1_2100 P) (ec47247_6126_1_2763 P))) (ec47247_6126_1_1321 P))) (ec47247_6126_1_2377 P ec47247_6126_1_1585 Bool.false (nat_lit 199) (ec47247_6126_1_2378 P (ec47247_6126_1_1090 P) (ec47247_6126_1_1043 P) ec47247_6126_1_886 ec47247_6126_1_958 (ec47247_6126_1_2371 P ec47247_6126_1_299 (ec47247_6126_1_1090 P) (ec47247_6126_1_2100 P) (ec47247_6126_1_2763 P)) (ec47247_6126_1_2374 P ec47247_6126_1_584 (ec47247_6126_1_1043 P) (ec47247_6126_1_2275 P) (ec47247_6126_1_2663 P)) (ec47247_6126_1_1044 P)))

omit hL in
theorem ec47247_6126_1_2993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1768 P) (ec47247_6126_1_1197 P)) (Nat.add ec47247_6126_1_1653 ec47247_6126_1_1673) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2677 P (ec47247_6126_1_1768 P) (ec47247_6126_1_1197 P) ec47247_6126_1_1653 ec47247_6126_1_1673 (ec47247_6126_1_2839 P) (ec47247_6126_1_2817 P)

omit hL in
theorem ec47247_6126_1_2997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) ec47247_6126_1_2078 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_2033 ec47247_6126_1_2078) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2379 P ec47247_6126_1_2033 ec47247_6126_1_2078 Bool.false Bool.true (ec47247_6126_1_2970 P)

omit hL in
theorem ec47247_6126_1_3007 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) ec47247_6126_1_800 ec47247_6126_1_1285 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_727 P) ec47247_6126_1_800) (Nat.add ec47247_6126_1_1446 ec47247_6126_1_1285) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2627 P (ec47247_6126_1_727 P) ec47247_6126_1_800 ec47247_6126_1_1446 ec47247_6126_1_1285 (ec47247_6126_1_2961 P)

omit hL in
theorem ec47247_6126_1_3008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_2073 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_742) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_742 (ec47247_6126_1_2073 P) (ec47247_6126_1_2446 P) (ec47247_6126_1_2938 P)

omit hL in
theorem ec47247_6126_1_3009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_742 (ec47247_6126_1_2446 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_742 (ec47247_6126_1_2073 P) (ec47247_6126_1_2446 P) (ec47247_6126_1_2938 P)

omit hL in
theorem ec47247_6126_1_3010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_2073 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_742) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_742 (ec47247_6126_1_2073 P) (ec47247_6126_1_2446 P) (ec47247_6126_1_2938 P)

omit hL in
theorem ec47247_6126_1_3011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_307 P (ec47247_6126_1_235 P)) ec47247_6126_1_2012 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_727 P) (ec47247_6126_1_307 P (ec47247_6126_1_235 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1426 ec47247_6126_1_2012) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2625 P (ec47247_6126_1_727 P) (ec47247_6126_1_307 P (ec47247_6126_1_235 P)) ec47247_6126_1_1426 ec47247_6126_1_2012 (ec47247_6126_1_2963 P)

omit hL in
theorem ec47247_6126_1_3015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_637 (ec47247_6126_1_2299 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_637 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2299 P) (ec47247_6126_1_2962 P)

omit hL in
theorem ec47247_6126_1_3016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 ec47247_6126_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P ec47247_6126_1_637 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2299 P) (ec47247_6126_1_2962 P)

omit hL in
theorem ec47247_6126_1_3017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 ec47247_6126_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P ec47247_6126_1_637 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2299 P) (ec47247_6126_1_2962 P)

omit hL in
theorem ec47247_6126_1_3057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec47247_6126_1_1409) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2622 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1409 (nat_lit 10000) (ec47247_6126_1_3017 P)

omit hL in
theorem ec47247_6126_1_3060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 380) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 380) ec47247_6126_1_1410) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2620 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1410 (nat_lit 380) (ec47247_6126_1_3016 P)

omit hL in
theorem ec47247_6126_1_3064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_1289 ec47247_6126_1_820) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2379 P ec47247_6126_1_1289 ec47247_6126_1_820 Bool.true Bool.true (ec47247_6126_1_2380 P ec47247_6126_1_778 ec47247_6126_1_267 ec47247_6126_1_791 ec47247_6126_1_751 (ec47247_6126_1_2376 P ec47247_6126_1_739 ec47247_6126_1_753 (nat_lit 100) (ec47247_6126_1_2371 P ec47247_6126_1_79 ec47247_6126_1_739 ec47247_6126_1_447 (ec47247_6126_1_2791 P))) (ec47247_6126_1_2381 P ec47247_6126_1_177 ec47247_6126_1_726 (nat_lit 70) (ec47247_6126_1_2801 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec47247_6126_1_2377 P ec47247_6126_1_748 Bool.true (nat_lit 1383505805528216371129) (ec47247_6126_1_2380 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2370 P)) (ec47247_6126_1_2801 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit hL in
theorem ec47247_6126_1_3066 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_732 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 ec47247_6126_1_567) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P ec47247_6126_1_567 (ec47247_6126_1_732 P) (ec47247_6126_1_2242 P) (ec47247_6126_1_3015 P)

omit hL in
theorem ec47247_6126_1_3067 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (ec47247_6126_1_732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 ec47247_6126_1_567) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P ec47247_6126_1_567 (ec47247_6126_1_732 P) (ec47247_6126_1_2242 P) (ec47247_6126_1_3015 P)

omit hL in
theorem ec47247_6126_1_3068 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_567 (ec47247_6126_1_2242 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_567 (ec47247_6126_1_732 P) (ec47247_6126_1_2242 P) (ec47247_6126_1_3015 P)

omit hL in
theorem ec47247_6126_1_3084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_1193 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_719) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_719 (ec47247_6126_1_1193 P) (ec47247_6126_1_2392 P) (ec47247_6126_1_3009 P)

omit hL in
theorem ec47247_6126_1_3085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_719 (ec47247_6126_1_2392 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_719 (ec47247_6126_1_1193 P) (ec47247_6126_1_2392 P) (ec47247_6126_1_3009 P)

omit hL in
theorem ec47247_6126_1_3086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1193 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_719) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_719 (ec47247_6126_1_1193 P) (ec47247_6126_1_2392 P) (ec47247_6126_1_3009 P)

omit hL in
theorem ec47247_6126_1_3087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_2038 P) ec47247_6126_1_2105 → @Eq.{1} Real (ec47247_6126_1_2073 P) (ec47247_6126_1_2038 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1517 ec47247_6126_1_2105) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2683 P (ec47247_6126_1_2073 P) (ec47247_6126_1_2038 P) ec47247_6126_1_1517 ec47247_6126_1_2105 (ec47247_6126_1_3010 P)

omit hL in
theorem ec47247_6126_1_3089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) ec47247_6126_1_2082 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_1701 ec47247_6126_1_2082) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2379 P ec47247_6126_1_1701 ec47247_6126_1_2082 Bool.true Bool.false (ec47247_6126_1_3064 P)

omit hL in
theorem ec47247_6126_1_3097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_99 P))) ec47247_6126_1_1438 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec47247_6126_1_2618 P) (ec47247_6126_1_99 P) ec47247_6126_1_1438 (ec47247_6126_1_3060 P)

omit hL in
theorem ec47247_6126_1_3105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_893 P) ec47247_6126_1_1637 → @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1449 ec47247_6126_1_1637) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2623 P (ec47247_6126_1_94 P) (ec47247_6126_1_893 P) ec47247_6126_1_1449 ec47247_6126_1_1637 (ec47247_6126_1_3057 P)

omit hL in
theorem ec47247_6126_1_3109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_956 P) (ec47247_6126_1_893 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1627 ec47247_6126_1_1613) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2623 P (ec47247_6126_1_893 P) (ec47247_6126_1_956 P) ec47247_6126_1_1627 ec47247_6126_1_1613 (ec47247_6126_1_2615 P ec47247_6126_1_871 (ec47247_6126_1_893 P) (ec47247_6126_1_2514 P) (ec47247_6126_1_2822 P)) (ec47247_6126_1_2617 P ec47247_6126_1_850 (ec47247_6126_1_956 P) (ec47247_6126_1_2473 P) (ec47247_6126_1_2834 P))

omit hL in
theorem ec47247_6126_1_3112 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1627 ec47247_6126_1_1613) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3109 P (ec47247_6126_1_939 P)

omit hL in
theorem ec47247_6126_1_3117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1410 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1380 ec47247_6126_1_1410) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2625 P (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1380 ec47247_6126_1_1410 (ec47247_6126_1_3066 P)

omit hL in
theorem ec47247_6126_1_3124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_947 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 ec47247_6126_1_423) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P ec47247_6126_1_423 (ec47247_6126_1_947 P) (ec47247_6126_1_2142 P) (ec47247_6126_1_3068 P)

omit hL in
theorem ec47247_6126_1_3125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_423 (ec47247_6126_1_2142 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_423 (ec47247_6126_1_947 P) (ec47247_6126_1_2142 P) (ec47247_6126_1_3068 P)

omit hL in
theorem ec47247_6126_1_3126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (ec47247_6126_1_947 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 ec47247_6126_1_423) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P ec47247_6126_1_423 (ec47247_6126_1_947 P) (ec47247_6126_1_2142 P) (ec47247_6126_1_3068 P)

omit hL in
theorem ec47247_6126_1_3147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y) → ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2585 P j x) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hxy : @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y)) ↦ @Eq.mpr.{0} (ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2585 P j x) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j)) (ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2268 P j (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j)) (@id.{0} (@Eq.{1} Prop (ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2585 P j x) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j)) (ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2268 P j (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j))) (@ec47247_6126_1_1198 P j (ec47247_6126_1_2505 P j x) (ec47247_6126_1_2506 P j y) (fun (_a : @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) ↦ ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2268 P j _a) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j)) hxy)) (@Eq.mpr.{0} (ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2268 P j (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j)) (ec47247_6126_1_1179 P j (ec47247_6126_1_2427 P j) (ec47247_6126_1_2101 P j)) (@id.{0} (@Eq.{1} Prop (ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2268 P j (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j)) (ec47247_6126_1_1179 P j (ec47247_6126_1_2427 P j) (ec47247_6126_1_2101 P j))) (@ec47247_6126_1_1198 P j (@ec47247_6126_1_2031 P j (@ec47247_6126_1_1175 P j (@MulOne.toMul.{0} (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_2269 P j))) (@ec47247_6126_1_1172 P j (@ec47247_6126_1_1182 P j (ec47247_6126_1_1855 P j)) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2427 P j) (ec47247_6126_1_2270 P j) (@inv_mul_cancel.{0} (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_1404 P j) (ec47247_6126_1_2506 P j y)))) (@Eq.refl.{1} (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_2427 P j)))

omit hL in
theorem ec47247_6126_1_3157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_947 P) ec47247_6126_1_1324 → @Eq.{1} Real (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1438 ec47247_6126_1_1324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2623 P (ec47247_6126_1_134 P) (ec47247_6126_1_947 P) ec47247_6126_1_1438 ec47247_6126_1_1324 (ec47247_6126_1_3097 P)

omit hL in
theorem ec47247_6126_1_3162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_2073 P) ec47247_6126_1_1537 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1467 ec47247_6126_1_1537) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2682 P (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) ec47247_6126_1_1467 ec47247_6126_1_1537 (ec47247_6126_1_3086 P)

omit hL in
theorem ec47247_6126_1_3164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_655) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_655 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2362 P) (ec47247_6126_1_3085 P)

omit hL in
theorem ec47247_6126_1_3165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_655 (ec47247_6126_1_2362 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_655 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2362 P) (ec47247_6126_1_3085 P)

omit hL in
theorem ec47247_6126_1_3166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_655) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_655 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec47247_6126_1_2362 P) (ec47247_6126_1_3085 P)

omit hL in
theorem ec47247_6126_1_3168 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_2070) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_2070 Bool.false (nat_lit 19660799) (ec47247_6126_1_3112 P)

omit hL in
theorem ec47247_6126_1_3173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (ec47247_6126_1_255 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 ec47247_6126_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P ec47247_6126_1_306 (ec47247_6126_1_255 P) (ec47247_6126_1_2097 P) (ec47247_6126_1_3125 P)

omit hL in
theorem ec47247_6126_1_3174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_306 (ec47247_6126_1_2097 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_306 (ec47247_6126_1_255 P) (ec47247_6126_1_2097 P) (ec47247_6126_1_3125 P)

omit hL in
theorem ec47247_6126_1_3175 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_255 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 ec47247_6126_1_306) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P ec47247_6126_1_306 (ec47247_6126_1_255 P) (ec47247_6126_1_2097 P) (ec47247_6126_1_3125 P)

omit hL in
theorem ec47247_6126_1_3176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_1035 P) ec47247_6126_1_1186 → @Eq.{1} Real (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1340 ec47247_6126_1_1186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2623 P (ec47247_6126_1_947 P) (ec47247_6126_1_1035 P) ec47247_6126_1_1340 ec47247_6126_1_1186 (ec47247_6126_1_3124 P)

omit hL in
theorem ec47247_6126_1_3199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_2040 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2086 ec47247_6126_1_2040) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_2086 ec47247_6126_1_2040 Bool.false Bool.false (ec47247_6126_1_3168 P)

omit hL in
theorem ec47247_6126_1_3200 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_202 (ec47247_6126_1_1921 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_202 ec47247_6126_1_739 (ec47247_6126_1_1921 P) (ec47247_6126_1_3174 P)

omit hL in
theorem ec47247_6126_1_3201 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_739) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 ec47247_6126_1_202) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P ec47247_6126_1_202 ec47247_6126_1_739 (ec47247_6126_1_1921 P) (ec47247_6126_1_3174 P)

omit hL in
theorem ec47247_6126_1_3202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) ec47247_6126_1_739 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 ec47247_6126_1_202) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P ec47247_6126_1_202 ec47247_6126_1_739 (ec47247_6126_1_1921 P) (ec47247_6126_1_3174 P)

omit hL in
theorem ec47247_6126_1_3203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_235 P) ec47247_6126_1_1692 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_255 P) (ec47247_6126_1_235 P)) (Nat.add ec47247_6126_1_1315 ec47247_6126_1_1692) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2627 P (ec47247_6126_1_255 P) (ec47247_6126_1_235 P) ec47247_6126_1_1315 ec47247_6126_1_1692 (ec47247_6126_1_3173 P)

omit hL in
theorem ec47247_6126_1_3204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1244 P)) ec47247_6126_1_1100 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_255 P) (ec47247_6126_1_1244 P))) (Nat.add ec47247_6126_1_1299 ec47247_6126_1_1100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2621 P (ec47247_6126_1_255 P) (ec47247_6126_1_1244 P) ec47247_6126_1_1299 ec47247_6126_1_1100 (ec47247_6126_1_3175 P)

omit hL in
theorem ec47247_6126_1_3205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec47247_6126_1_1432) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2684 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1432 (nat_lit 10000) (ec47247_6126_1_3166 P)

omit hL in
theorem ec47247_6126_1_3219 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_626 (ec47247_6126_1_2291 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_626 (ec47247_6126_1_1455 P) (ec47247_6126_1_2291 P) (ec47247_6126_1_3165 P)

omit hL in
theorem ec47247_6126_1_3220 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1455 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_626) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_626 (ec47247_6126_1_1455 P) (ec47247_6126_1_2291 P) (ec47247_6126_1_3165 P)

omit hL in
theorem ec47247_6126_1_3233 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec47247_6126_1_739) (Nat.mul (nat_lit 2) ec47247_6126_1_1249) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2620 P ec47247_6126_1_739 ec47247_6126_1_1249 (nat_lit 2) (ec47247_6126_1_3202 P)

omit hL in
theorem ec47247_6126_1_3234 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec47247_6126_1_739)) (Nat.mul (nat_lit 2) ec47247_6126_1_1245) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2622 P ec47247_6126_1_739 ec47247_6126_1_1245 (nat_lit 2) (ec47247_6126_1_3201 P)

omit hL in
theorem ec47247_6126_1_3242 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (ec47247_6126_1_1035 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 ec47247_6126_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P ec47247_6126_1_114 (ec47247_6126_1_1035 P) (ec47247_6126_1_1596 P) (ec47247_6126_1_3200 P)

omit hL in
theorem ec47247_6126_1_3243 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_114 (ec47247_6126_1_1596 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_114 (ec47247_6126_1_1035 P) (ec47247_6126_1_1596 P) (ec47247_6126_1_3200 P)

omit hL in
theorem ec47247_6126_1_3248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_691 P))) (Nat.mul (nat_lit 4) ec47247_6126_1_1330) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (Nat.add (Nat.add ec47247_6126_1_2687 ec47247_6126_1_2705) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec47247_6126_1_1330) ec47247_6126_1_1478)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (Nat.add ec47247_6126_1_2687 ec47247_6126_1_2705) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1193 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_691 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) (Nat.add ec47247_6126_1_2687 ec47247_6126_1_2705) (ec47247_6126_1_1193 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_691 P)) ec47247_6126_1_1478 (Nat.mul (nat_lit 4) ec47247_6126_1_1330) (ec47247_6126_1_3084 P)

omit hL in
theorem ec47247_6126_1_3259 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_893 P) ec47247_6126_1_1607 → @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1465 ec47247_6126_1_1607) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2681 P (ec47247_6126_1_94 P) (ec47247_6126_1_893 P) ec47247_6126_1_1465 ec47247_6126_1_1607 (ec47247_6126_1_3205 P)

omit hL in
theorem ec47247_6126_1_3263 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_1455 P))) (Nat.mul (nat_lit 4) ec47247_6126_1_1414) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2684 P (ec47247_6126_1_1455 P) ec47247_6126_1_1414 (nat_lit 4) (ec47247_6126_1_3220 P)

omit hL in
theorem ec47247_6126_1_3267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_732 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_519) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_519 (ec47247_6126_1_732 P) (ec47247_6126_1_2228 P) (ec47247_6126_1_3219 P)

omit hL in
theorem ec47247_6126_1_3268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_732 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_519) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_519 (ec47247_6126_1_732 P) (ec47247_6126_1_2228 P) (ec47247_6126_1_3219 P)

omit hL in
theorem ec47247_6126_1_3269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_519 (ec47247_6126_1_2228 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_519 (ec47247_6126_1_732 P) (ec47247_6126_1_2228 P) (ec47247_6126_1_3219 P)

omit hL in
theorem ec47247_6126_1_3277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1069 ec47247_6126_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2617 P ec47247_6126_1_64 ec47247_6126_1_177 (ec47247_6126_1_1358 P) (ec47247_6126_1_3243 P)

omit hL in
theorem ec47247_6126_1_3278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 ec47247_6126_1_64) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P ec47247_6126_1_64 ec47247_6126_1_177 (ec47247_6126_1_1358 P) (ec47247_6126_1_3243 P)

omit hL in
theorem ec47247_6126_1_3279 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P) ec47247_6126_1_64 (ec47247_6126_1_1358 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2614 P ec47247_6126_1_64 ec47247_6126_1_177 (ec47247_6126_1_1358 P) (ec47247_6126_1_3243 P)

omit hL in
theorem ec47247_6126_1_3290 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_255 P) (ec47247_6126_1_235 P)) (Nat.add ec47247_6126_1_1315 ec47247_6126_1_1692) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3203 P (ec47247_6126_1_2617 P ec47247_6126_1_1019 (ec47247_6126_1_235 P) (ec47247_6126_1_2566 P) (ec47247_6126_1_2616 P))

omit hL in
theorem ec47247_6126_1_3295 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13955839661557492218057338388480) ec47247_6126_1_1069 (ec47247_6126_1_2591 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1244 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1069 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2615 P (nat_lit 1) (ec47247_6126_1_1244 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13955839661557492218057338388480)) (ec47247_6126_1_3279 P)

omit hL in
theorem ec47247_6126_1_3298 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_6126_1_177)) (Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1137) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2622 P ec47247_6126_1_177 ec47247_6126_1_1137 (nat_lit 18446744073709551616) (ec47247_6126_1_3278 P)

omit hL in
theorem ec47247_6126_1_3300 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_1193 P) ec47247_6126_1_1478 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1431 ec47247_6126_1_1478) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2682 P (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P) ec47247_6126_1_1431 ec47247_6126_1_1478 (ec47247_6126_1_3263 P)

omit hL in
theorem ec47247_6126_1_3302 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1442 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1371 ec47247_6126_1_1442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2685 P (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec47247_6126_1_1371 ec47247_6126_1_1442 (ec47247_6126_1_3268 P)

omit hL in
theorem ec47247_6126_1_3303 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_472 (ec47247_6126_1_2160 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_472 (ec47247_6126_1_691 P) (ec47247_6126_1_2160 P) (ec47247_6126_1_3269 P)

omit hL in
theorem ec47247_6126_1_3304 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_691 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_472) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_472 (ec47247_6126_1_691 P) (ec47247_6126_1_2160 P) (ec47247_6126_1_3269 P)

omit hL in
theorem ec47247_6126_1_3322 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add (nat_lit 0) ec47247_6126_1_1136) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2619 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec47247_6126_1_177 (nat_lit 0) ec47247_6126_1_1136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec47247_6126_1_2618 P)) (ec47247_6126_1_3277 P)

omit hL in
theorem ec47247_6126_1_3323 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add (nat_lit 0) ec47247_6126_1_1136) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3322 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit hL in
theorem ec47247_6126_1_3325 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_732 P) ec47247_6126_1_1390 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1200 ec47247_6126_1_1390) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2619 P ec47247_6126_1_271 (ec47247_6126_1_732 P) ec47247_6126_1_1200 ec47247_6126_1_1390 (ec47247_6126_1_3298 P)

omit hL in
theorem ec47247_6126_1_3331 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_770 P) (ec47247_6126_1_247 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1604 ec47247_6126_1_1531) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2885 P (ec47247_6126_1_2617 P ec47247_6126_1_758 (ec47247_6126_1_770 P) (ec47247_6126_1_2438 P) (ec47247_6126_1_2856 P))

omit hL in
theorem ec47247_6126_1_3332 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1604 ec47247_6126_1_1531) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3331 P (ec47247_6126_1_601 P)

omit hL in
theorem ec47247_6126_1_3335 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_691 P))) (Nat.mul (nat_lit 4) ec47247_6126_1_1330) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2684 P (ec47247_6126_1_691 P) ec47247_6126_1_1330 (nat_lit 4) (ec47247_6126_1_3304 P)

omit hL in
theorem ec47247_6126_1_3337 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_368 (ec47247_6126_1_2010 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_368 (ec47247_6126_1_947 P) (ec47247_6126_1_2010 P) (ec47247_6126_1_3303 P)

omit hL in
theorem ec47247_6126_1_3343 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 3488959915389373054128313335807)) ec47247_6126_1_1204) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_1204 Bool.true (nat_lit 3488959915389373054128313335807) (ec47247_6126_1_3323 P)

omit hL in
theorem ec47247_6126_1_3356 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1449 ec47247_6126_1_1637) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3105 P (ec47247_6126_1_2617 P ec47247_6126_1_871 (ec47247_6126_1_893 P) (ec47247_6126_1_2514 P) (ec47247_6126_1_2822 P))

omit hL in
theorem ec47247_6126_1_3359 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1449 ec47247_6126_1_1637) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3356 P (ec47247_6126_1_1606 P)

omit hL in
theorem ec47247_6126_1_3361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6126_1_2034) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_2034 Bool.false (nat_lit 65535) (ec47247_6126_1_3332 P)

omit hL in
theorem ec47247_6126_1_3367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_222 (ec47247_6126_1_1926 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_222 (ec47247_6126_1_155 P) (ec47247_6126_1_1926 P) (ec47247_6126_1_3337 P)

omit hL in
theorem ec47247_6126_1_3368 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_155 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_222) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_222 (ec47247_6126_1_155 P) (ec47247_6126_1_1926 P) (ec47247_6126_1_3337 P)

omit hL in
theorem ec47247_6126_1_3369 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (ec47247_6126_1_155 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_222) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_222 (ec47247_6126_1_155 P) (ec47247_6126_1_1926 P) (ec47247_6126_1_3337 P)

omit hL in
theorem ec47247_6126_1_3379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_2021) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_2021 Bool.false (nat_lit 19660799) (ec47247_6126_1_3359 P)

omit hL in
theorem ec47247_6126_1_3397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_956 P) (ec47247_6126_1_893 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1612 ec47247_6126_1_1581) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2913 P (ec47247_6126_1_2940 P)

omit hL in
theorem ec47247_6126_1_3398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1612 ec47247_6126_1_1581) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3397 P (ec47247_6126_1_939 P)

omit hL in
theorem ec47247_6126_1_3400 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_155 P))) (Nat.mul (nat_lit 4) ec47247_6126_1_1233) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2684 P (ec47247_6126_1_155 P) ec47247_6126_1_1233 (nat_lit 4) (ec47247_6126_1_3368 P)

omit hL in
theorem ec47247_6126_1_3403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_142 (ec47247_6126_1_1577 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_142 (ec47247_6126_1_1035 P) (ec47247_6126_1_1577 P) (ec47247_6126_1_3367 P)

omit hL in
theorem ec47247_6126_1_3406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_1668 P) ec47247_6126_1_1696 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_155 P) (ec47247_6126_1_1668 P)) (Nat.add ec47247_6126_1_1256 ec47247_6126_1_1696) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2677 P (ec47247_6126_1_155 P) (ec47247_6126_1_1668 P) ec47247_6126_1_1256 ec47247_6126_1_1696 (ec47247_6126_1_3369 P)

omit hL in
theorem ec47247_6126_1_3422 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6126_1_2050) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_2050 Bool.false (nat_lit 65535) (ec47247_6126_1_3398 P)

omit hL in
theorem ec47247_6126_1_3423 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec47247_6126_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 ec47247_6126_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P ec47247_6126_1_52 ec47247_6126_1_177 (ec47247_6126_1_1351 P) (ec47247_6126_1_3403 P)

omit hL in
theorem ec47247_6126_1_3424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P) ec47247_6126_1_52 (ec47247_6126_1_1351 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2674 P ec47247_6126_1_52 ec47247_6126_1_177 (ec47247_6126_1_1351 P) (ec47247_6126_1_3403 P)

omit hL in
theorem ec47247_6126_1_3425 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) ec47247_6126_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec47247_6126_1_1063 ec47247_6126_1_52) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2673 P ec47247_6126_1_52 ec47247_6126_1_177 (ec47247_6126_1_1351 P) (ec47247_6126_1_3403 P)

omit hL in
theorem ec47247_6126_1_3428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_1768 P) ec47247_6126_1_1653 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_212 P) (ec47247_6126_1_1768 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1319 ec47247_6126_1_1653) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2682 P (ec47247_6126_1_212 P) (ec47247_6126_1_1768 P) ec47247_6126_1_1319 ec47247_6126_1_1653 (ec47247_6126_1_3400 P)

omit hL in
theorem ec47247_6126_1_3430 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y) → ec47247_6126_1_1179 P j (ec47247_6126_1_2708 P j x y) (ec47247_6126_1_2101 P j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hxy : @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y)) ↦ @Eq.mpr.{0} (ec47247_6126_1_1179 P j (ec47247_6126_1_2708 P j x y) (ec47247_6126_1_2101 P j)) (ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2585 P j x) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j)) (@id.{0} (@Eq.{1} Prop (ec47247_6126_1_1179 P j (ec47247_6126_1_2708 P j x y) (ec47247_6126_1_2101 P j)) (ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j (ec47247_6126_1_2585 P j x) (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j))) (@ec47247_6126_1_1198 P j (ec47247_6126_1_2504 P j (@ec47247_6126_1_186 P (@DivInvMonoid.toInv.{0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@Group.toDivInvMonoid.{0} (@ec47247_6126_1_75 P Int Int.instCommRing) (ec47247_6126_1_662 P))) x)) (ec47247_6126_1_2585 P j x) (fun (_a : @ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) ↦ ec47247_6126_1_1179 P j (ec47247_6126_1_2265 P j _a (ec47247_6126_1_2506 P j y)) (ec47247_6126_1_2101 P j)) (@map_inv.{0, 0, 0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (@MonoidHom.{0, 0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_928 P) (ec47247_6126_1_2099 P j)) (ec47247_6126_1_2261 P j) (ec47247_6126_1_662 P) (ec47247_6126_1_1863 P j) (ec47247_6126_1_2260 P j) (ec47247_6126_1_170 P j) x))) (ec47247_6126_1_3147 P j x y hxy)

omit hL in
theorem ec47247_6126_1_3448 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_1701 ec47247_6126_1_2082) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3089 P (ec47247_6126_1_2876 P)

omit hL in
theorem ec47247_6126_1_3450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec47247_6126_1_1244 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec47247_6126_1_1063 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2676 P (nat_lit 1) (ec47247_6126_1_1244 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46519465538770930647838490744)) (ec47247_6126_1_3424 P)

omit hL in
theorem ec47247_6126_1_3451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec47247_6126_1_177)) (Nat.mul (nat_lit 18446744073709551616) ec47247_6126_1_1161) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2684 P ec47247_6126_1_177 ec47247_6126_1_1161 (nat_lit 18446744073709551616) (ec47247_6126_1_3423 P)

omit hL in
theorem ec47247_6126_1_3452 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec47247_6126_1_177) (Nat.mul (nat_lit 1048576) ec47247_6126_1_1147) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2678 P ec47247_6126_1_177 ec47247_6126_1_1147 (nat_lit 1048576) (ec47247_6126_1_3425 P)

omit hL in
theorem ec47247_6126_1_3456 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2245 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2060 ec47247_6126_1_2245) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2060 ec47247_6126_1_2245 Bool.false Bool.false (ec47247_6126_1_3422 P)

omit hL in
theorem ec47247_6126_1_3467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) ec47247_6126_1_2319 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2370 P) (Nat.add ec47247_6126_1_2252 ec47247_6126_1_2319) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2379 P ec47247_6126_1_2252 ec47247_6126_1_2319 Bool.true Bool.true (ec47247_6126_1_3448 P)

omit hL in
theorem ec47247_6126_1_3470 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_155 P) (ec47247_6126_1_1668 P)) (Nat.add ec47247_6126_1_1256 ec47247_6126_1_1696) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3406 P (ec47247_6126_1_2673 P ec47247_6126_1_1017 (ec47247_6126_1_1668 P) (ec47247_6126_1_2659 P) (ec47247_6126_1_2672 P))

omit hL in
theorem ec47247_6126_1_3478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec47247_6126_1_1244 P))) (Nat.mul (nat_lit 65536) ec47247_6126_1_1126) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2684 P (ec47247_6126_1_1244 P) ec47247_6126_1_1126 (nat_lit 65536) (ec47247_6126_1_3450 P)

omit hL in
theorem ec47247_6126_1_3479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_732 P) ec47247_6126_1_1369 → @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1205 ec47247_6126_1_1369) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2682 P ec47247_6126_1_271 (ec47247_6126_1_732 P) ec47247_6126_1_1205 ec47247_6126_1_1369 (ec47247_6126_1_3451 P)

omit hL in
theorem ec47247_6126_1_3504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_2073 P) (ec47247_6126_1_2038 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1517 ec47247_6126_1_2105) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3087 P (ec47247_6126_1_2993 P)

omit hL in
theorem ec47247_6126_1_3505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2675 P) (ec47247_6126_1_1398 P) ec47247_6126_1_1980 → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1308 P) (ec47247_6126_1_1398 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1166 ec47247_6126_1_1980) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2682 P (ec47247_6126_1_1308 P) (ec47247_6126_1_1398 P) ec47247_6126_1_1166 ec47247_6126_1_1980 (ec47247_6126_1_3478 P)

omit hL in
theorem ec47247_6126_1_3506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1517 ec47247_6126_1_2105) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3504 P (ec47247_6126_1_2037 P)

omit hL in
theorem ec47247_6126_1_3519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_893 P) (ec47247_6126_1_94 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1465 ec47247_6126_1_1607) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3259 P (ec47247_6126_1_2673 P ec47247_6126_1_837 (ec47247_6126_1_893 P) (ec47247_6126_1_2546 P) (ec47247_6126_1_2853 P))

omit hL in
theorem ec47247_6126_1_3521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1465 ec47247_6126_1_1607) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3519 P (ec47247_6126_1_1606 P)

omit hL in
theorem ec47247_6126_1_3522 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1380 ec47247_6126_1_1410) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3117 P (ec47247_6126_1_3016 P)

omit hL in
theorem ec47247_6126_1_3523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1380 ec47247_6126_1_1410) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3522 P (ec47247_6126_1_90 P)

omit hL in
theorem ec47247_6126_1_3533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 2)) ec47247_6126_1_2238) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_2238 Bool.false (nat_lit 2) (ec47247_6126_1_3506 P)

omit hL in
theorem ec47247_6126_1_3536 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1193 P) (ec47247_6126_1_2073 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1467 ec47247_6126_1_1537) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3162 P (ec47247_6126_1_3008 P)

omit hL in
theorem ec47247_6126_1_3538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 189136895999)) ec47247_6126_1_1929) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_1929 Bool.false (nat_lit 189136895999) (ec47247_6126_1_3523 P)

omit hL in
theorem ec47247_6126_1_3539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec47247_6126_1_2019) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_2019 Bool.false (nat_lit 65535) (ec47247_6126_1_3521 P)

omit hL in
theorem ec47247_6126_1_3549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_1511 P) ec47247_6126_1_800)) (Nat.add ec47247_6126_1_1481 ec47247_6126_1_1293) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2957 P (ec47247_6126_1_3234 P)

omit hL in
theorem ec47247_6126_1_3554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_2051 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1952 ec47247_6126_1_2051) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_1952 ec47247_6126_1_2051 Bool.false Bool.false (ec47247_6126_1_3538 P)

omit hL in
theorem ec47247_6126_1_3557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2039 ec47247_6126_1_2222) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2039 ec47247_6126_1_2222 Bool.false Bool.false (ec47247_6126_1_3539 P)

omit hL in
theorem ec47247_6126_1_3558 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_212 P) (ec47247_6126_1_1768 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1319 ec47247_6126_1_1653) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3428 P (ec47247_6126_1_2839 P)

omit hL in
theorem ec47247_6126_1_3559 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_727 P) ec47247_6126_1_800) (Nat.add ec47247_6126_1_1446 ec47247_6126_1_1285) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3007 P (ec47247_6126_1_3233 P)

omit hL in
theorem ec47247_6126_1_3560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_947 P) (ec47247_6126_1_134 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1438 ec47247_6126_1_1324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3157 P (ec47247_6126_1_3126 P)

omit hL in
theorem ec47247_6126_1_3561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_1237 P) ec47247_6126_1_1656 → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1782 P) (ec47247_6126_1_1237 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1931 ec47247_6126_1_1656) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2625 P (ec47247_6126_1_1782 P) (ec47247_6126_1_1237 P) ec47247_6126_1_1931 ec47247_6126_1_1656 (ec47247_6126_1_3549 P)

omit hL in
theorem ec47247_6126_1_3564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1438 ec47247_6126_1_1324) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3560 P (ec47247_6126_1_1837 P)

omit hL in
theorem ec47247_6126_1_3580 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_1930) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_1930 Bool.false (nat_lit 19660799) (ec47247_6126_1_3564 P)

omit hL in
theorem ec47247_6126_1_3581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P), @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y) → ec47247_6126_1_1179 P j (ec47247_6126_1_2504 P j (ec47247_6126_1_1611 P x y)) (ec47247_6126_1_2101 P j) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (j : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Label P) (x y : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Mask P) (hxy : @Eq.{1} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) x) (@DFunLike.coe.{1, 1, 1} (@MonoidHom.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (fun (x : @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) ↦ @OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MonoidHom.instFunLike.{0, 0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) Int Int.instCommRing) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} Int Int.instCommRing (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@MulOneClass.toMulOne.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@Monoid.toMulOneClass.{0} (@OAI.NumberTheory.ABC.Decoder.G.{0} (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P)))) (@OAI.LinearAlgebra.Unitriangular.instMonoid.{0} (ZMod (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (ZMod.commRing (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) (OAI.NumberTheory.ABC.Effective.Fold.reduceHom (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.s P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.prime P j)) y)) ↦ @Eq.mpr.{0} (ec47247_6126_1_1179 P j (ec47247_6126_1_2504 P j (ec47247_6126_1_1611 P x y)) (ec47247_6126_1_2101 P j)) (ec47247_6126_1_1179 P j (ec47247_6126_1_2708 P j x y) (ec47247_6126_1_2101 P j)) (@id.{0} (@Eq.{1} Prop (ec47247_6126_1_1179 P j (ec47247_6126_1_2504 P j (ec47247_6126_1_1611 P x y)) (ec47247_6126_1_2101 P j)) (ec47247_6126_1_1179 P j (ec47247_6126_1_2708 P j x y) (ec47247_6126_1_2101 P j))) (@ec47247_6126_1_1198 P j (ec47247_6126_1_2504 P j (ec47247_6126_1_1138 P (ec47247_6126_1_1010 P x) y)) (ec47247_6126_1_2708 P j x y) (ec47247_6126_1_2270 P j) (@map_mul.{0, 0, 0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (@MonoidHom.{0, 0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_928 P) (ec47247_6126_1_2099 P j)) (ec47247_6126_1_660 P) (ec47247_6126_1_1402 P j) (ec47247_6126_1_2261 P j) (@MonoidHomClass.toMulHomClass.{0, 0, 0} (@MonoidHom.{0, 0} (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_928 P) (ec47247_6126_1_2099 P j)) (@ec47247_6126_1_75 P Int Int.instCommRing) (@ec47247_6126_1_75 P (ZMod (ec47247_6126_1_654 P j)) (ec47247_6126_1_690 P j)) (ec47247_6126_1_928 P) (ec47247_6126_1_2099 P j) (ec47247_6126_1_2261 P j) (ec47247_6126_1_2260 P j)) (ec47247_6126_1_170 P j) (ec47247_6126_1_1010 P x) y))) (ec47247_6126_1_3430 P j x y hxy)

omit hL in
theorem ec47247_6126_1_3584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_727 P) (ec47247_6126_1_307 P (ec47247_6126_1_235 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1426 ec47247_6126_1_2012) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3011 P (ec47247_6126_1_3290 P)

omit hL in
theorem ec47247_6126_1_3611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1035 P) (ec47247_6126_1_947 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1340 ec47247_6126_1_1186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3176 P (ec47247_6126_1_3242 P)

omit hL in
theorem ec47247_6126_1_3615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1340 ec47247_6126_1_1186) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3611 P (ec47247_6126_1_997 P)

omit hL in
theorem ec47247_6126_1_3621 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec47247_6126_1_1497 P) (ec47247_6126_1_1193 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1431 ec47247_6126_1_1478) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3300 P (ec47247_6126_1_3084 P)

omit hL in
theorem ec47247_6126_1_3622 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1768 P) (ec47247_6126_1_1714 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1658 ec47247_6126_1_2007) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2683 P (ec47247_6126_1_1768 P) (ec47247_6126_1_1714 P) ec47247_6126_1_1658 ec47247_6126_1_2007 (ec47247_6126_1_2676 P ec47247_6126_1_912 (ec47247_6126_1_1768 P) (ec47247_6126_1_2570 P) (ec47247_6126_1_2816 P)) (ec47247_6126_1_3470 P)

omit hL in
theorem ec47247_6126_1_3624 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1658 ec47247_6126_1_2007) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3622 P (ec47247_6126_1_1709 P)

omit hL in
theorem ec47247_6126_1_3628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1200 ec47247_6126_1_1390) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3325 P (ec47247_6126_1_3067 P)

omit hL in
theorem ec47247_6126_1_3637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.mul (Nat.succ (nat_lit 19660799)) ec47247_6126_1_1832) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2624 P ec47247_6126_1_1832 Bool.false (nat_lit 19660799) (ec47247_6126_1_3615 P)

omit hL in
theorem ec47247_6126_1_3645 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 3)) ec47247_6126_1_2218) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_2218 Bool.false (nat_lit 3) (ec47247_6126_1_3624 P)

omit hL in
theorem ec47247_6126_1_3646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_732 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1371 ec47247_6126_1_1442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3302 P (ec47247_6126_1_3164 P)

omit hL in
theorem ec47247_6126_1_3647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1371 ec47247_6126_1_1442) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3646 P (ec47247_6126_1_90 P)

omit hL in
theorem ec47247_6126_1_3652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_1954 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1864 ec47247_6126_1_1954) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_1864 ec47247_6126_1_1954 Bool.false Bool.false (ec47247_6126_1_3637 P)

omit hL in
theorem ec47247_6126_1_3654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_1782 P) (ec47247_6126_1_1237 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1931 ec47247_6126_1_1656) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3561 P (ec47247_6126_1_2617 P ec47247_6126_1_913 (ec47247_6126_1_1237 P) (ec47247_6126_1_2538 P) (ec47247_6126_1_2796 P))

omit hL in
theorem ec47247_6126_1_3662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_255 P) (ec47247_6126_1_1244 P))) (Nat.add ec47247_6126_1_1299 ec47247_6126_1_1100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3204 P (ec47247_6126_1_3295 P)

omit hL in
theorem ec47247_6126_1_3664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.mul (Nat.succ (nat_lit 630456319)) ec47247_6126_1_1950) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2680 P ec47247_6126_1_1950 Bool.false (nat_lit 630456319) (ec47247_6126_1_3647 P)

omit hL in
theorem ec47247_6126_1_3667 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec47247_6126_1_1237 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_727 P) ec47247_6126_1_800) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1660 ec47247_6126_1_1919) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2625 P (ec47247_6126_1_1237 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec47247_6126_1_727 P) ec47247_6126_1_800) ec47247_6126_1_1660 ec47247_6126_1_1919 (ec47247_6126_1_2615 P ec47247_6126_1_913 (ec47247_6126_1_1237 P) (ec47247_6126_1_2538 P) (ec47247_6126_1_2796 P)) (ec47247_6126_1_3559 P)

omit hL in
theorem ec47247_6126_1_3672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec47247_6126_1_2618 P) (ec47247_6126_1_1511 P) ec47247_6126_1_1476 → @Eq.{1} Real (ec47247_6126_1_1511 P) (ec47247_6126_1_1421 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1798 ec47247_6126_1_1476) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2623 P (ec47247_6126_1_1421 P) (ec47247_6126_1_1511 P) ec47247_6126_1_1798 ec47247_6126_1_1476 (ec47247_6126_1_3662 P)

omit hL in
theorem ec47247_6126_1_3678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2018 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1962 ec47247_6126_1_2018) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_1962 ec47247_6126_1_2018 Bool.false Bool.true (ec47247_6126_1_3664 P)

omit hL in
theorem ec47247_6126_1_3686 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (Nat.add (Nat.add ec47247_6126_1_2687 ec47247_6126_1_2705) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec47247_6126_1_1330) ec47247_6126_1_1478)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (Nat.add ec47247_6126_1_2687 ec47247_6126_1_2705) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1193 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_691 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3248 P (ec47247_6126_1_3335 P)

omit hL in
theorem ec47247_6126_1_3687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (Nat.add (Nat.add ec47247_6126_1_2687 ec47247_6126_1_2705) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) ec47247_6126_1_1330) ec47247_6126_1_1478)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (Nat.add ec47247_6126_1_2687 ec47247_6126_1_2705) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1193 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_691 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3686 P (nat_lit 0)

omit hL in
theorem ec47247_6126_1_3688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (Nat.add ec47247_6126_1_2687 ec47247_6126_1_2705) s → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1193 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_691 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3687 P (@Eq.refl.{1} Bool Bool.true)

omit hL in
theorem ec47247_6126_1_3689 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46519465538770930647838490744) ec47247_6126_1_1063 (ec47247_6126_1_2668 P)) (Nat.add ec47247_6126_1_2687 ec47247_6126_1_2705) Bool.true → @LE.le.{0} Real Real.instLE (ec47247_6126_1_1193 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec47247_6126_1_691 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3688 P Bool.true

omit hL in
theorem ec47247_6126_1_3700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2086 ec47247_6126_1_2040) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3199 P (ec47247_6126_1_3379 P)

omit hL in
theorem ec47247_6126_1_3714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) ec47247_6126_1_2250 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2322 ec47247_6126_1_2250) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2626 P ec47247_6126_1_2322 ec47247_6126_1_2250 Bool.false Bool.false (ec47247_6126_1_3700 P)

omit hL in
theorem ec47247_6126_1_3750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec47247_6126_1_271 (ec47247_6126_1_732 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_1205 ec47247_6126_1_1369) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3479 P (ec47247_6126_1_3267 P)

omit hL in
theorem ec47247_6126_1_3785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec47247_6126_1_1511 P) (ec47247_6126_1_1421 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1798 ec47247_6126_1_1476) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3672 P (ec47247_6126_1_2909 P)

omit hL in
theorem ec47247_6126_1_3798 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1952 ec47247_6126_1_2051) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3554 P (ec47247_6126_1_3361 P)

omit hL in
theorem ec47247_6126_1_3812 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2060 ec47247_6126_1_2245) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3456 P (ec47247_6126_1_3533 P)

omit hL in
theorem ec47247_6126_1_3821 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) ec47247_6126_1_2369 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2396 ec47247_6126_1_2369) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_2679 P ec47247_6126_1_2396 ec47247_6126_1_2369 Bool.false Bool.false (ec47247_6126_1_3812 P)

omit hL in
theorem ec47247_6126_1_3856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2039 ec47247_6126_1_2222) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3557 P (ec47247_6126_1_3645 P)

omit hL in
theorem ec47247_6126_1_3860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_1864 ec47247_6126_1_1954) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3652 P (ec47247_6126_1_3580 P)

omit hL in
theorem ec47247_6126_1_3931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2618 P) (Nat.add ec47247_6126_1_2322 ec47247_6126_1_2250) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3714 P (ec47247_6126_1_3860 P)

omit hL in
theorem ec47247_6126_1_3946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec47247_6126_1_2675 P) (Nat.add ec47247_6126_1_2396 ec47247_6126_1_2369) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec47247_6126_1_3821 P (ec47247_6126_1_3856 P)

omit hL in
theorem ec47247_6126_1_3998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (ec47247_6126_1_14 (ec47247_6126_1_2394 P) (ec47247_6126_1_798 P)) → @LT.lt.{0} Real Real.instLT (ec47247_6126_1_798 P) (ec47247_6126_1_2394 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (ec47247_6126_1_14 (ec47247_6126_1_2394 P) (ec47247_6126_1_798 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec47247_6126_1_2394 P) (ec47247_6126_1_798 P) h

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


